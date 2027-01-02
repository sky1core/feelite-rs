# SPDX-License-Identifier: Apache-2.0
from argparse import ArgumentParser
from copy import deepcopy
import hashlib
from importlib import import_module
from itertools import count
import json
from pathlib import Path

from syntax_llbc import boolean_list_length, declared, name, nodes, reject, statements


def require(condition, part):
    if not condition:
        raise ValueError("Unexpected linear evaluator " + part)


def kind(statement):
    data = statement["kind"]
    return data if isinstance(data, str) else next(iter(data))


def calls(crate, seq):
    return [name(crate["fun_decls"][n["Call"]["call"]["func"]["Regular"]["kind"]["Fun"]])
            for n in nodes(seq) if "Call" in n and isinstance(n["Call"], dict) and "call" in n["Call"]]


def cases(switch, ty, *, grouped=False):
    data = switch["data"]
    variants = ty["kind"]["Enum"]
    blocks = switch["branches"]
    fallback = data["fallback"]
    require((grouped and (fallback is None or 0 <= fallback < len(blocks)))
            or (fallback is None and len(variants) == len(blocks)), name(ty) + " coverage")
    tags, positions, result = set(), set(), {}
    for term, pos in data["branches"]:
        decl, tag = term["Untagged"]["kind"]["Discriminant"]
        require(decl["id"] == ty["def_id"] and 0 <= tag < len(variants)
                and variants[tag]["id"] == tag and tag not in tags, name(ty) + " discriminant")
        require(0 <= pos < len(blocks) and (grouped or pos not in positions),
                name(ty) + " branch target")
        tags.add(tag)
        positions.add(pos)
        result[variants[tag]["name"]] = blocks[pos]["statements"]
    if fallback is not None:
        require(fallback not in positions and len(tags) < len(variants), name(ty) + " fallback")
        positions.add(fallback)
        for tag, variant in enumerate(variants):
            require(variant["id"] == tag, name(ty) + " consecutive tags")
            if tag not in tags:
                result[variant["name"]] = blocks[fallback]["statements"]
    require(len(positions) == len(blocks) and len(result) == len(variants),
            name(ty) + " distinct cases")
    return result


def enum_switches(fn, ty, grouped):
    return (s["kind"]["Switch"] for s in statements(fn)
            if kind(s) == "Switch" and (grouped or s["kind"]["Switch"]["data"]["fallback"] is None)
            and any(term["Untagged"]["kind"].get("Discriminant", [{}])[0].get("id") == ty["def_id"]
                    for term, _ in s["kind"]["Switch"]["data"]["branches"]))


def select(crate, fn, path, *, kept=None, excluded=None, grouped=False):
    ty = declared(crate, "type_decls", path)
    switch, = enum_switches(fn, ty, grouped)
    by_name = cases(switch, ty, grouped=grouped)
    if kept is not None:
        require(kept <= by_name.keys(), "kept " + path)
        excluded = by_name.keys() - kept
    require(excluded <= by_name.keys(), "excluded " + path)
    kept_blocks = {id(block) for label, block in by_name.items() if label not in excluded}
    rejected = set()
    for label in excluded:
        block = by_name[label]
        if id(block) not in kept_blocks and id(block) not in rejected:
            reject(block)
            rejected.add(id(block))


def check_source(fn, digest):
    require(hashlib.sha256(fn["item_meta"]["source_text"].encode()).hexdigest() == digest, name(fn) + " source")


def select_call_arguments(crate, call, selection):
    check_source(call, "ddb9a1575e35f78898cf380fb80a8a4919aa67879e393009f3eed43a657010bc")
    option, = (ty for ty in crate["type_decls"] if ty and name(ty) == "core::option::Option")
    dispatch, = enum_switches(call, option, False)
    by_name = cases(dispatch, option)
    reject(by_name["Some" if selection == "positional" else "None"])


def split_loop(fn):
    seq = statements(fn)
    index, = (i for i, s in enumerate(seq) if kind(s) == "Loop")
    stmt = seq[index]
    loop = stmt["kind"]["Loop"]["statements"]
    tail = seq[index + 1:]
    require(kind(tail[-1]) == "Return" and
            all(kind(s) not in ("Loop", "Break", "Continue", "Return") for s in tail[:-1]),
            name(fn) + " loop exit")
    return seq[:index], stmt, loop, tail


def recursive_helper(crate, fn, suffix):
    functions = crate["fun_decls"]
    ident = {"Fun": len(functions)}
    label = {"Ident": [suffix, 0]}
    helper = deepcopy(fn)
    helper["def_id"] = ident["Fun"]
    helper["item_meta"]["name"][-1] = label
    helper["item_meta"]["source_text"] = None
    item, = (v for v in crate["item_names"] if v["key"] == {"Fun": fn["def_id"]})
    crate["item_names"].append({"key": ident, "value": [*item["value"][:-1], label]})
    short_names = [v for v in crate["short_names"] if v["key"] == {"Fun": fn["def_id"]}]
    require(len(short_names) <= 1, suffix + " short name")
    for item in short_names:
        crate["short_names"].append({"key": ident, "value": [*item["value"][:-1], label]})
    functions.append(helper)
    order = crate["ordered_decls"]
    for group in order:
        if fn["def_id"] in group.get("Fun", {}).get("Rec", []):
            group["Fun"]["Rec"].append(ident["Fun"])
            break
    else:
        order.insert(order.index({"Fun": {"NonRec": fn["def_id"]}}), {"Fun": {"Rec": [ident["Fun"]]}})
    return helper, ident


def loop_arguments(body, arg_count, swaps, fresh):
    body["locals"]["arg_count"] = arg_count
    slots = body["locals"]["locals"]
    for left, right in swaps:
        slots[left], slots[right] = slots[right], slots[left]
        slots[left]["index"], slots[right]["index"] = left, right
        for node in nodes(body["body"]):
            for tag in ("Local", "StorageLive", "StorageDead"):
                if node.get(tag) in (left, right):
                    node[tag] = left + right - node[tag]
    for node in nodes(body["body"]):
        if {"id", "kind", "span"} <= node.keys():
            node["id"] = next(fresh)


def lift_loop_transfers(seq, on_break, on_continue):
    result = []
    for position, item in enumerate(seq):
        tag = kind(item)
        if tag in ("Break", "Continue"):
            require(position == len(seq) - 1 and item["kind"][tag] == 0, "loop transfer position")
            result.extend(deepcopy(on_break) if tag == "Break" else on_continue(item))
        else:
            copied = deepcopy(item)
            if tag == "Switch":
                for branch in copied["kind"]["Switch"]["branches"]:
                    branch["statements"] = lift_loop_transfers(branch["statements"], on_break, on_continue)
            result.append(copied)
    return result


def lift_run(crate, fn, fresh):
    check_source(fn, "3758ed2a629c80a889383fb80db7f3fe1bb10ab920e07551d131cca06e986b27")
    head, stmt, loop, tail = split_loop(fn)
    body = fn["body"]["Structured"]
    slots = body["locals"]["locals"]
    require(body["locals"]["arg_count"] == 4 and
            [arg["name"] for arg in slots[1:5]] == ["state", "program", "machine", "budget"] and
            [arg["index"] for arg in slots[:5]] == list(range(5)), "run arguments")
    require([s["kind"] for s in head] == [{"StorageLive": 0}], "run setup")
    require(calls(crate, loop) == ["feelite::eval::source_eval::step", "core::result::branch",
                                  "core::result::from_residual", "feelite::eval::source_eval::take_temp"],
            "run calls")
    transfers = [n["kind"] for n in nodes(loop)
                 if isinstance(n.get("kind"), dict) and n["kind"].keys() & {"Continue", "Break", "Loop"}]
    require(transfers == [{"Break": 0}, {"Break": 0}, {"Continue": 0}], "run loop transfers")
    require({"Fun": {"NonRec": fn["def_id"]}} in crate["ordered_decls"], "run declaration order")

    helper, ident = recursive_helper(crate, fn, "run_next")
    carried = (1, 2, 3, 4)
    helper_body = helper["body"]["Structured"]

    state = slots[1]["ty"]["Untagged"]["Ref"]
    regions = [state[0], state[1]["Untagged"]["Adt"]["generics"]["regions"][0],
               slots[2]["ty"]["Untagged"]["Ref"][0], slots[3]["ty"]["Untagged"]["Ref"][0]]

    def place(index):
        return {"kind": {"Local": index}, "ty": slots[index]["ty"]}

    template = next(s["kind"]["Call"] for s in loop if kind(s) == "Call")

    def recurse(source):
        reference = {"kind": ident, "generics": {
            "regions": regions, "types": [], "const_generics": [], "trait_refs": []}}
        operation = deepcopy(template)
        operation["dest"] = place(0)
        operation["call"]["func"] = {"Regular": reference}
        operation["call"]["args"] = [{"Move": place(i)} for i in carried]
        return [dict(source, kind={"Call": operation}),
                *(dict(source, kind={"StorageDead": i}) for i in reversed(carried)),
                dict(source, kind="Return")]

    helper_body["body"]["statements"] = [deepcopy(head[0]), *lift_loop_transfers(loop, tail, recurse)]
    body["body"]["statements"] = [*head, *recurse(stmt)]
    for span in nodes([helper_body["body"], body["body"]]):
        if {"id", "kind", "span"} <= span.keys():
            span["id"] = next(fresh)


def empty_deferred_bodies(crate, fn, fresh):
    check_source(fn, "8253881578ef0a891f6207f5f3a3776f999393c715114212f4f4c815a2a8df44")
    head, _, loop, tail = split_loop(fn)
    index, = (i for i, s in enumerate(loop) if kind(s) == "Switch")
    prefix, switch = loop[:index], deepcopy(loop[index])
    option, = (t for t in crate["type_decls"] if t and name(t) == "core::option::Option")
    branches = cases(switch["kind"]["Switch"], option)
    require(branches.keys() == {"Some", "None"} and not branches["Some"]
            and branches["None"][-1]["kind"] == {"Break": 0}
            and loop[-1]["kind"] == {"Continue": 0}, "deferred-body loop transfers")
    require([kind(s) for s in prefix] ==
            ["StorageLive", "StorageLive", "StorageLive", "Assign", "Assign", "Call", "StorageDead"] and
            calls(crate, prefix) == ["alloc::vec::into_iter::next"], "deferred-body iterator")
    require(all(kind(s) in ("Drop", "StorageDead") for s in branches["None"][:-1]),
            "deferred-body empty cleanup")
    branches["None"][-1:] = tail
    branches["Some"].append(dict(switch, id=next(fresh), kind="UndefinedBehavior"))
    statements(fn)[:] = [*head, *prefix, switch]


def lift_list_children(crate, fn, fresh):
    check_source(fn, "a4ed8b109eaf40039af7de696762c035a6a35925677bf36b15b26b14dc7001f6")
    expr_kind = declared(crate, "type_decls", "syntax::ast::ExprKind")
    switch, = enum_switches(fn, expr_kind, False)
    branch = cases(switch, expr_kind)["List"]
    pos, = (i for i, s in enumerate(branch) if kind(s) == "Loop")
    stmt = branch[pos]
    loop = stmt["kind"]["Loop"]["statements"]
    require(calls(crate, loop) == ["core::iter::adapters::enumerate::next",
                                   "feelite::eval::linear::lower_into", "feelite::eval::linear::emit"],
            "list child loop calls")
    require([s["kind"] for s in branch[pos + 1:pos + 4]] ==
            [{"StorageDead": 258}, {"StorageDead": 256}, {"StorageDead": 255}], "list loop exit")
    choose, = (s["kind"]["Switch"] for s in loop if kind(s) == "Switch")
    option, = (t for t in crate["type_decls"] if t and name(t) == "core::option::Option")
    arms = cases(choose, option)
    require(not arms["Some"] and [s["kind"] for s in arms["None"]] == [{"Break": 0}]
            and loop[-1]["kind"] == {"Continue": 0}, "list child loop transfers")

    body = fn["body"]["Structured"]
    slots = body["locals"]["locals"]
    require(body["locals"]["arg_count"] == 4 and
            [slots[i]["name"] for i in (1, 2, 3, 4, 240, 255)] ==
            ["self", "expr", "kind", "destination", "first", "iter"],
            "list child loop state")
    unit = slots[266]["ty"]
    require(unit["Untagged"]["Adt"]["builtin"] == "Tuple"
            and not unit["Untagged"]["Adt"]["generics"]["types"], "list helper result")
    require(sum(fn["def_id"] in v.get("Fun", {}).get("Rec", []) for v in crate["ordered_decls"]) == 1,
            "list declaration group")

    helper, ident = recursive_helper(crate, fn, "lower_list_children")

    iter_type = deepcopy(slots[255]["ty"])
    iter_regions, = (n["regions"] for n in nodes(iter_type) if n.get("regions"))
    require(iter_regions == [{"Body": 185}], "list iterator region")
    iter_regions[:] = [{"Var": {"Free": 0}}]
    signature = helper["signature"]
    signature["inputs"][2:] = [deepcopy(slots[240]["ty"]), iter_type]
    signature["output"] = deepcopy(unit)

    def place(i):
        return {"kind": {"Local": i}, "ty": slots[i]["ty"]}

    def at(source, op):
        return dict(source, id=next(fresh), kind=op)

    def assignment(i):
        result, = (s["kind"]["Assign"][1] for s in loop if kind(s) == "Assign"
                   and s["kind"]["Assign"][0]["kind"] == {"Local": i})
        return result

    borrow_self = {"Assign": [place(267), assignment(267)]}
    borrow_expr = {"Assign": [place(272), assignment(272)]}
    copy_first = assignment(262)["Use"][0]
    regions = [slots[255]["ty"]["Untagged"]["Adt"]["generics"]["types"][0]
               ["Untagged"]["Adt"]["generics"]["regions"][0], slots[267]["ty"]["Untagged"]["Ref"][0]]
    reference = {"Regular": {"kind": ident, "generics": {
        "regions": regions, "types": [], "const_generics": [], "trait_refs": []}}}
    template, = (s["kind"]["Call"] for s in loop if kind(s) == "Call"
                 and s["kind"]["Call"]["dest"]["kind"] == {"Local": 266})

    def call(source, result):
        operation = deepcopy(template)
        operation["dest"] = result
        operation["call"]["func"] = reference
        operation["call"]["args"] = [{"Move": place(267)}, {"Move": place(272)},
                                     copy_first, {"Move": place(255)}]
        operation["on_unwind"]["statements"] = [at(source, "UnwindResume")]
        return [at(source, {"StorageLive": 267}), at(source, borrow_self),
                at(source, {"StorageLive": 272}), at(source, borrow_expr),
                at(source, {"Call": operation}),
                at(source, {"StorageDead": 272}), at(source, {"StorageDead": 267})]

    helper_body = helper["body"]["Structured"]
    helper_slots = helper_body["locals"]["locals"]
    helper_slots[0]["ty"] = unit
    loop = deepcopy(loop)
    helper_choose, = (s["kind"]["Switch"] for s in loop if kind(s) == "Switch")
    end = cases(helper_choose, option)["None"]
    end[:] = [at(stmt, {"Assign": [{"kind": {"Local": 0}, "ty": unit},
                                    {"Aggregate": [{"Adt": [unit["Untagged"]["Adt"], None, None]}, []]}]}),
              at(stmt, "Return")]
    loop[-1:] = [*call(stmt, {"kind": {"Local": 0}, "ty": unit}), at(stmt, "Return")]
    helper_body["body"]["statements"] = [at(stmt, {"StorageLive": 0}), *deepcopy(loop)]

    loop_arguments(helper_body, 4, ((3, 240), (4, 255)), fresh)

    branch[pos:pos + 4] = [at(stmt, {"StorageLive": 266}), *call(stmt, place(266)),
                          at(stmt, {"StorageDead": 266}), at(stmt, {"StorageDead": 255})]


def lift_call_arguments(crate, fn, fresh):
    check_source(fn, "b73723a050848f2be2bef6e6a0966463b2b77bc8f7f645f59183848e89f03b01")
    head, stmt, loop, tail = split_loop(fn)
    require(calls(crate, loop) == ["core::iter::adapters::enumerate::next",
                                   "feelite::eval::linear::lower_into"], "call loop calls")
    require([s["kind"] for s in tail[:3]] ==
            [{"StorageDead": 28}, {"StorageDead": 26}, {"StorageDead": 25}]
            and loop[-1]["kind"] == {"Continue": 0}, "call loop exit")
    body = fn["body"]["Structured"]
    slots = body["locals"]["locals"]
    require(body["locals"]["arg_count"] == 5 and
            [slots[i]["name"] for i in (1, 9, 25)] == ["self", "first", "iter"] and
            head[1]["kind"] == {"StorageLive": 38}, "call loop state")

    helper, ident = recursive_helper(crate, fn, "call_loop")

    iter_type = deepcopy(slots[25]["ty"])
    iter_regions, = (n["regions"] for n in nodes(iter_type) if n.get("regions"))
    require(iter_regions == [{"Body": 27}], "call iterator region")
    iter_regions[:] = [{"Var": {"Free": 0}}]
    helper["signature"]["inputs"][1:] = [deepcopy(slots[9]["ty"]), iter_type]

    def place(index):
        return {"kind": {"Local": index}, "ty": slots[index]["ty"]}

    def at(op):
        return dict(stmt, id=next(fresh), kind=op)

    def assignment(index):
        result, = (s["kind"]["Assign"][1] for s in loop if kind(s) == "Assign"
                   and s["kind"]["Assign"][0]["kind"] == {"Local": index})
        return result

    borrow = {"Assign": [place(32), assignment(32)]}
    first = assignment(35)["Use"][0]
    template, = (s["kind"]["Call"] for s in loop if kind(s) == "Call"
                 and s["kind"]["Call"]["dest"]["kind"] == {"Local": 31})
    self_region, lower_type, _ = slots[32]["ty"]["Untagged"]["Ref"]
    lower_region, = lower_type["Untagged"]["Adt"]["generics"]["regions"]

    def invoke(result):
        operation = deepcopy(template)
        operation["dest"] = result
        operation["call"]["func"] = {"Regular": {"kind": ident, "generics": {
            "regions": [lower_region, self_region], "types": [], "const_generics": [], "trait_refs": []}}}
        operation["call"]["args"] = [{"Move": place(32)}, first, {"Move": place(25)}]
        return [at({"StorageLive": 32}), at(borrow), at({"Call": operation}), at({"StorageDead": 32})]

    loop = deepcopy(loop)
    choose, = (s["kind"]["Switch"] for s in loop if kind(s) == "Switch")
    option, = (t for t in crate["type_decls"] if t and name(t) == "core::option::Option")
    arms = cases(choose, option)
    require(not arms["Some"] and [s["kind"] for s in arms["None"]] == [{"Break": 0}],
            "call argument exhaustion")
    unit_return, = (s["kind"] for s in tail if kind(s) == "Assign"
                    and s["kind"]["Assign"][0]["kind"] == {"Local": 0})
    arms["None"][:] = [at(unit_return), at("Return")]
    loop[-1:] = [*invoke(place(0)), at("Return")]
    helper_body = helper["body"]["Structured"]
    helper_body["body"]["statements"] = deepcopy([head[0], head[1], *loop])
    loop_arguments(helper_body, 3, ((2, 9), (3, 25)), fresh)

    statements(fn)[:] = [*head, at({"StorageLive": 31}), *invoke(place(31)),
                         at({"StorageDead": 31}), *tail[2:]]


def tail_call(source, fn, call, arguments, regions, fresh):
    slots = fn["body"]["Structured"]["locals"]["locals"]

    def place(index):
        return {"kind": {"Local": index}, "ty": slots[index]["ty"]}

    operation = deepcopy(call)
    operation["call"]["func"] = {"Regular": {
        "kind": {"Fun": fn["def_id"]},
        "generics": {"regions": regions,
                     "types": [], "const_generics": [], "trait_refs": []}}}
    operation["call"]["args"] = [{"Move": place(i)} for i in arguments]
    operation["dest"] = place(0)
    operation["on_unwind"]["statements"] = [dict(source, id=next(fresh), kind="UnwindResume")]
    return [dict(source, id=next(fresh), kind={"Call": operation}),
            dict(source, id=next(fresh), kind="Return")]


def lift_next_row(crate, fn, fresh):
    check_source(fn, "b1978ad0555701d18b23448364a8143fbcf503b51e12b245b18050a7013a50f2")
    head, _, loop, tail = split_loop(fn)
    option, = (t for t in crate["type_decls"] if t and name(t) == "core::option::Option")
    visit = cases(loop[0]["kind"]["Switch"], option, grouped=True)["Some"]
    call, = (s["kind"]["Call"] for s in visit if kind(s) == "Call")
    slots = fn["body"]["Structured"]["locals"]["locals"]
    regions = [slots[i]["ty"]["Untagged"]["Ref"][0] for i in (2, 1)]
    body = [*head, *lift_loop_transfers(loop, tail, lambda s: tail_call(s, fn, call, (1, 2, 3), regions, fresh))]
    statements(fn)[:] = body
    order = crate["ordered_decls"]
    item = {"Fun": {"NonRec": fn["def_id"]}}
    order[order.index(item)] = {"Fun": {"Rec": [fn["def_id"]]}}


def lift_row_registers(crate, fn, fresh):
    check_source(fn, "cc4ca277760f39a1bbf95c5f00400749511051753b29b002954683126bcec5b7")
    head, stmt, loop, tail = split_loop(fn)
    helper, _ = recursive_helper(crate, fn, "collect_enclosing_rows")
    body = helper["body"]["Structured"]
    slots = body["locals"]["locals"]
    extra = (13, 16, 17)
    require([slots[i]["name"] for i in extra] == ["first", "enclosing", "parent"], "row loop state")
    helper["signature"]["inputs"].extend(deepcopy(slots[i]["ty"]) for i in extra)
    call = loop[7]["kind"]["Call"]
    regions = [slots[1]["ty"]["Untagged"]["Ref"][1]["Untagged"]["Adt"]["generics"]["regions"][0],
               slots[1]["ty"]["Untagged"]["Ref"][0], slots[2]["ty"]["Untagged"]["Ref"][0]]

    def recur(source):
        return tail_call(source, helper, call, (1, 2, *extra), regions, fresh)

    entry = recur(stmt)
    body["body"]["statements"] = [deepcopy(head[0]), *lift_loop_transfers(loop, tail, recur)]
    loop_arguments(body, 5, tuple(zip((3, 4, 5), extra)), fresh)
    statements(fn)[:] = [*head, *entry]


def lower_branches(crate, f, selection):
    import_module("prepare-parser-llbc").finish_branches(selection)
    ty = declared(crate, "type_decls", "syntax::ast::ExprKind")
    switch, = enum_switches(f, ty, False)
    row = cases(switch, ty)["RowName"]
    path = "alloc::vec::into_boxed_slice"
    if kind(row[0]) != "UndefinedBehavior":
        option, = (t for t in crate["type_decls"] if t and name(t) == "core::option::Option")
        dispatch, = (s["kind"]["Switch"] for s in row if kind(s) == "Switch")
        candidates = cases(dispatch, option, grouped=True)["Some"]
        require(path in calls(crate, candidates), "row-name register list")
        reject(candidates)
    box, = (fn for fn in crate["fun_decls"] if fn and name(fn) == path)
    index = box["def_id"]
    require(not any(n.get("Fun") == index for n in nodes(crate["fun_decls"])), "unused row-name allocation")
    crate["ordered_decls"].remove({"Fun": {"NonRec": index}})
    crate["fun_decls"][index] = None


def prepare(crate, instructions, targets, expressions, operations, cloned_values,
            outlined=None, call_arguments=None):
    def function(path):
        return declared(crate, "fun_decls", path)

    fresh = count(1 + max(n["id"] for n in nodes(crate["fun_decls"]) if {"id", "kind", "span"} <= n.keys()))
    select(crate, function("eval::source_eval::step"), "eval::linear::Instr",
           kept=instructions, excluded={"ReadRowName"})
    if outlined is not None:
        require(instructions is not None and "Outlined" in instructions, "outlined selection without dispatch")
        select(crate, function("eval::source_eval::step_outlined"), "eval::linear::Outlined",
               kept=outlined)
    select(crate, function("eval::linear::lower_expr"), "syntax::ast::ExprKind",
           kept=expressions, excluded={"List", "Context"})
    if expressions is not None and "List" in expressions:
        lift_list_children(crate, function("eval::linear::lower_expr"), fresh)
    lift_call_arguments(crate, function("eval::linear::call"), fresh)
    if targets is not None:
        select(crate, function("eval::source_eval::call"), "eval::linear::Target", kept=targets)
    if call_arguments is not None:
        require(instructions is not None and "Call" in instructions and targets,
                "call arguments without call selection")
        select_call_arguments(crate, function("eval::source_eval::call"), call_arguments)
    if expressions is not None:
        select(crate, function("eval::linear::operation"), "syntax::ast::ExprKind",
               kept=expressions, grouped=True)
    for method, path, kept in (
        ("eval::linear::text", "eval::linear::Operation", operations),
        ("value::clone", "value::Value", cloned_values),
    ):
        if kept is not None:
            ty = declared(crate, "type_decls", path)
            fn, = (fn for fn in crate["fun_decls"]
                   if fn and name(fn) == "feelite::" + method and isinstance(fn["body"], dict)
                   and any(enum_switches(fn, ty, False)))
            select(crate, fn, path, kept=kept)
    boolean_list_length(crate, function("eval::eval_builtin_values"), fresh)
    lift_run(crate, function("eval::source_eval::run"), fresh)
    empty_deferred_bodies(crate, function("eval::linear::lower"), fresh)
    lift_next_row(crate, function("syntax::ast::next_row"), fresh)
    lift_row_registers(crate, function("eval::linear::row_registers"), fresh)
    lower_branches(crate, function("eval::linear::lower_expr"),
                   function("eval::linear::lower_selection"))


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    for selection in ("instructions", "targets", "expressions", "operations", "cloned-values"):
        parser.add_argument("--" + selection, nargs="*", type=str)
    parser.add_argument("--outlined", nargs="+", type=str)
    parser.add_argument("--call-arguments", choices=("positional", "named"))
    parser.add_argument("--index-mir", type=Path)
    args = parser.parse_args()
    selections = [None if arms is None else set(arms)
                  for arms in (args.instructions, args.targets, args.expressions,
                               args.operations, args.cloned_values)]
    data = json.loads(args.source.read_bytes())
    prepare(data["translated"], *selections,
            outlined=None if args.outlined is None else set(args.outlined),
            call_arguments=args.call_arguments)
    if args.index_mir is not None:
        require(set(args.outlined or ()) == {"BeginIndex", "Index"}, "index receiver selection")
        crate = data["translated"]
        fresh = count(1 + max(n["id"] for n in nodes(crate["fun_decls"])
                              if {"id", "kind", "span"} <= n.keys()))
        prepare_index = import_module("prepare-expression-stack").prepare_index
        mir, = args.index_mir.glob("*finish_filter_index-{closure#2}.*.nll.*.mir")
        prepare_index(crate, mir.read_text(), fresh)
    args.output.write_text(json.dumps(data, separators=(",", ":")))
