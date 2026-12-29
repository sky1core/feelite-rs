# SPDX-License-Identifier: Apache-2.0
from argparse import ArgumentParser
from copy import deepcopy
import hashlib
from importlib import import_module
from itertools import count
import json
from pathlib import Path

from syntax_llbc import declared, name, nodes, reject, statements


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


def lift_run(crate, fn, fresh):
    check_source(fn, "f54c2a532a12a06f182b6d00df0712fe2c465dd3c9cd9f8c1995bcc423fbf7a3")
    head, stmt, loop, tail = split_loop(fn)
    body = fn["body"]["Structured"]
    slots = body["locals"]["locals"]
    require(body["locals"]["arg_count"] == 3 and
            [arg["name"] for arg in slots[1:5]] == ["state", "program", "machine", "budget"] and
            [arg["index"] for arg in slots[:5]] == list(range(5)), "run arguments")
    require([kind(s) for s in head] == ["StorageLive", "StorageLive", "Call", "Borrowck"] and
            head[0]["kind"] == {"StorageLive": 0} and
            calls(crate, head) == ["feelite::eval::state::new"], "run setup")
    require(calls(crate, loop) == ["feelite::eval::source_eval::step", "core::result::branch",
                                  "core::result::from_residual", "feelite::eval::source_eval::take_temp"],
            "run calls")
    transfers = [n["kind"] for n in nodes(loop)
                 if isinstance(n.get("kind"), dict) and n["kind"].keys() & {"Continue", "Break", "Loop"}]
    require(transfers == [{"Break": 0}, {"Break": 0}, {"Continue": 0}], "run loop transfers")

    declarations = crate["fun_decls"]
    helper = deepcopy(fn)
    ident = {"Fun": len(declarations)}
    helper["def_id"] = ident["Fun"]
    label = {"Ident": ["run_next", 0]}
    helper["item_meta"]["name"][-1] = label
    helper["item_meta"]["source_text"] = None
    carried = (1, 2, 3, 4)
    helper["signature"]["inputs"].append(deepcopy(slots[4]["ty"]))
    helper_body = helper["body"]["Structured"]
    helper_body["locals"]["arg_count"] = len(carried)
    item, = (v for v in crate["item_names"] if v["key"] == {"Fun": fn["def_id"]})
    crate["item_names"].append({"key": ident, "value": [*item["value"][:-1], label]})
    short_names = [v for v in crate["short_names"] if v["key"] == {"Fun": fn["def_id"]}]
    require(len(short_names) <= 1, "run short name")
    for item in short_names:
        crate["short_names"].append({"key": ident, "value": [*item["value"][:-1], label]})

    state = slots[1]["ty"]["Untagged"]["Ref"]
    regions = [state[0], state[1]["Untagged"]["Adt"]["generics"]["regions"][0],
               slots[2]["ty"]["Untagged"]["Ref"][0], slots[3]["ty"]["Untagged"]["Ref"][0]]

    def place(index):
        return {"kind": {"Local": index}, "ty": slots[index]["ty"]}

    def recurse(source):
        reference = {"kind": ident, "generics": {
            "regions": regions, "types": [], "const_generics": [], "trait_refs": []}}
        operation = deepcopy(head[2]["kind"]["Call"])
        operation["dest"] = place(0)
        operation["call"]["func"] = {"Regular": reference}
        operation["call"]["args"] = [{"Move": place(i)} for i in carried]
        return [dict(source, kind={"Call": operation}),
                *(dict(source, kind={"StorageDead": i}) for i in reversed(carried)),
                dict(source, kind="Return")]

    def lift(seq):
        result = []
        for position, item in enumerate(seq):
            tag = kind(item)
            if tag in ("Break", "Continue"):
                require(position == len(seq) - 1, "run loop transfer position")
                result.extend(deepcopy(tail) if tag == "Break" else recurse(item))
            else:
                copied = deepcopy(item)
                if tag == "Switch":
                    for branch in copied["kind"]["Switch"]["branches"]:
                        branch["statements"] = lift(branch["statements"])
                result.append(copied)
        return result

    helper_body["body"]["statements"] = [deepcopy(head[0]), *lift(loop)]
    body["body"]["statements"] = [*head, *recurse(stmt)]
    for span in nodes([helper_body["body"], body["body"]]):
        if {"id", "kind", "span"} <= span.keys():
            span["id"] = next(fresh)
    declarations.append(helper)
    order = crate["ordered_decls"]
    order.insert(order.index({"Fun": {"NonRec": fn["def_id"]}}), {"Fun": {"Rec": [ident["Fun"]]}})


def empty_deferred_bodies(crate, fn, fresh):
    check_source(fn, "5ecbdbc7765df1119c4d6a15868cded92477be05c57ea74dbedfcb958950b5e9")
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
    check_source(fn, "4e6befd061dd18867aeca9d14535039fd40d202d1ce977de68bcc4143c2e1fe0")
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
            [{"StorageDead": 220}, {"StorageDead": 218}, {"StorageDead": 217}], "list loop exit")
    choose, = (s["kind"]["Switch"] for s in loop if kind(s) == "Switch")
    option, = (t for t in crate["type_decls"] if t and name(t) == "core::option::Option")
    arms = cases(choose, option)
    require(not arms["Some"] and [s["kind"] for s in arms["None"]] == [{"Break": 0}]
            and loop[-1]["kind"] == {"Continue": 0}, "list child loop transfers")

    body = fn["body"]["Structured"]
    slots = body["locals"]["locals"]
    require(body["locals"]["arg_count"] == 3 and
            [slots[i]["name"] for i in (1, 2, 202, 217)] == ["self", "expr", "first", "iter"],
            "list child loop state")
    unit = slots[228]["ty"]
    require(unit["Untagged"]["Adt"]["builtin"] == "Tuple"
            and not unit["Untagged"]["Adt"]["generics"]["types"], "list helper result")

    functions = crate["fun_decls"]
    ident = {"Fun": len(functions)}
    helper = deepcopy(fn)
    label = {"Ident": ["lower_list_children", 0]}
    helper["def_id"] = ident["Fun"]
    helper["item_meta"]["name"][-1] = label
    helper["item_meta"]["source_text"] = None
    item, = (v for v in crate["item_names"] if v["key"] == {"Fun": fn["def_id"]})
    crate["item_names"].append({"key": ident, "value": [*item["value"][:-1], label]})
    for item in [v for v in crate["short_names"] if v["key"] == {"Fun": fn["def_id"]}]:
        crate["short_names"].append({"key": ident, "value": [*item["value"][:-1], label]})

    iter_type = deepcopy(slots[217]["ty"])
    iter_regions, = (n["regions"] for n in nodes(iter_type) if n.get("regions"))
    require(iter_regions == [{"Body": 156}], "list iterator region")
    iter_regions[:] = [{"Var": {"Free": 0}}]
    signature = helper["signature"]
    signature["inputs"][2:] = [deepcopy(slots[202]["ty"]), iter_type]
    signature["output"] = deepcopy(unit)

    def place(i):
        return {"kind": {"Local": i}, "ty": slots[i]["ty"]}

    def at(source, op):
        return dict(source, id=next(fresh), kind=op)

    def assignment(i):
        result, = (s["kind"]["Assign"][1] for s in loop if kind(s) == "Assign"
                   and s["kind"]["Assign"][0]["kind"] == {"Local": i})
        return result

    borrow_self = {"Assign": [place(229), assignment(229)]}
    borrow_expr = {"Assign": [place(234), assignment(234)]}
    copy_first = assignment(224)["Use"][0]
    regions = [slots[217]["ty"]["Untagged"]["Adt"]["generics"]["types"][0]
               ["Untagged"]["Adt"]["generics"]["regions"][0], slots[229]["ty"]["Untagged"]["Ref"][0]]
    reference = {"Regular": {"kind": ident, "generics": {
        "regions": regions, "types": [], "const_generics": [], "trait_refs": []}}}
    template, = (s["kind"]["Call"] for s in loop if kind(s) == "Call"
                 and s["kind"]["Call"]["dest"]["kind"] == {"Local": 228})

    def call(source, result):
        operation = deepcopy(template)
        operation["dest"] = result
        operation["call"]["func"] = reference
        operation["call"]["args"] = [{"Move": place(229)}, {"Move": place(234)},
                                     copy_first, {"Move": place(217)}]
        operation["on_unwind"]["statements"] = [at(source, "UnwindResume")]
        return [at(source, {"StorageLive": 229}), at(source, borrow_self),
                at(source, {"StorageLive": 234}), at(source, borrow_expr),
                at(source, {"Call": operation}),
                at(source, {"StorageDead": 234}), at(source, {"StorageDead": 229})]

    helper_body = helper["body"]["Structured"]
    helper_slots = helper_body["locals"]["locals"]
    helper_slots[0]["ty"] = unit
    helper_body["locals"]["arg_count"] = 4
    loop = deepcopy(loop)
    helper_choose, = (s["kind"]["Switch"] for s in loop if kind(s) == "Switch")
    end = cases(helper_choose, option)["None"]
    end[:] = [at(stmt, {"Assign": [{"kind": {"Local": 0}, "ty": unit},
                                    {"Aggregate": [{"Adt": [unit["Untagged"]["Adt"], None, None]}, []]}]}),
              at(stmt, "Return")]
    loop[-1:] = [*call(stmt, {"kind": {"Local": 0}, "ty": unit}), at(stmt, "Return")]
    helper_body["body"]["statements"] = [at(stmt, {"StorageLive": 0}), *deepcopy(loop)]

    for left, right in ((3, 202), (4, 217)):
        helper_slots[left], helper_slots[right] = helper_slots[right], helper_slots[left]
        helper_slots[left]["index"], helper_slots[right]["index"] = left, right
        for node in nodes(helper_body["body"]):
            for tag in ("Local", "StorageLive", "StorageDead"):
                if node.get(tag) in (left, right):
                    node[tag] = left + right - node[tag]
    for node in nodes(helper_body["body"]):
        if {"id", "kind", "span"} <= node.keys():
            node["id"] = next(fresh)

    branch[pos:pos + 4] = [at(stmt, {"StorageLive": 228}), *call(stmt, place(228)),
                          at(stmt, {"StorageDead": 228}), at(stmt, {"StorageDead": 217})]
    functions.append(helper)
    group, = (entry["Fun"]["Rec"] for entry in crate["ordered_decls"]
              if fn["def_id"] in entry.get("Fun", {}).get("Rec", []))
    group.append(ident["Fun"])


def prepare(crate, instructions, targets, expressions, operations, cloned_values,
            outlined=None, call_arguments=None):
    def function(path):
        return declared(crate, "fun_decls", path)

    fresh = count(1 + max(n["id"] for n in nodes(crate["fun_decls"]) if {"id", "kind", "span"} <= n.keys()))
    select(crate, function("eval::source_eval::step"), "eval::linear::Instr",
           kept=instructions, excluded=set())
    if outlined is not None:
        require(instructions is not None and "Outlined" in instructions, "outlined selection without dispatch")
        select(crate, function("eval::source_eval::step_outlined"), "eval::linear::Outlined",
               kept=outlined)
    select(crate, function("eval::linear::lower_expr"), "syntax::ast::ExprKind",
           kept=expressions, excluded={"List", "Context"})
    if expressions is not None and "List" in expressions:
        lift_list_children(crate, function("eval::linear::lower_expr"), fresh)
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
    lift_run(crate, function("eval::source_eval::run"), fresh)
    empty_deferred_bodies(crate, function("eval::linear::lower"), fresh)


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
