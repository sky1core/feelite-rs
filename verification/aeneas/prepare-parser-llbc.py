# SPDX-License-Identifier: Apache-2.0
from collections import Counter
from itertools import count
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import sys

from syntax_llbc import (
    boolean_test, call, clone, copied, declared, fresh_ids, invoke, local, moved, name, nodes,
    projection, ref_to, reject, require, scalar, sequence, statements, variants,
)


def function(c, path):
    return declared(c, "fun_decls", "syntax::parser::" + path)


def branches(test):
    return [sequence(b) for b in test["kind"]["Switch"]["branches"]]


def cases(c, stmt, path):
    switch = stmt["kind"]["Switch"]
    data = switch["data"]
    source, ty, tags = variants(c, data, path)
    labels = {}
    for key, i in data["branches"]:
        enum, tag = key["Untagged"]["kind"]["Discriminant"]
        require(ty == enum and 0 <= tag < len(tags) and tags[tag] not in labels, path + " discriminant")
        labels[tags[tag]] = i
    dest = list(labels.values())
    if data["fallback"] is not None:
        dest.append(data["fallback"])
    require(set(dest) == set(range(len(switch["branches"]))), path + " arms")
    return source, tags, labels


def isolate(c, stmt, path, keep, defaults=()):
    switch = stmt["kind"]["Switch"]
    data = switch["data"]
    source, tags, labels = cases(c, stmt, path)
    selected = {labels[tag] for tag in keep}
    fallback = data["fallback"]
    ids = fresh_ids(c)
    if defaults:
        require(fallback is not None and not labels.keys() & set(defaults), path + " default")
        require(fallback not in labels.values(), path + " distinct fallback")
        selected.add(fallback)
        for tag in defaults:
            key = deepcopy(data["branches"][0][0])
            key["Untagged"]["kind"]["Discriminant"][1] = tags.index(tag)
            data["branches"].append([key, fallback])
        data["fallback"] = len(switch["branches"])
        switch["branches"].append(dict(switch["branches"][fallback], statements=[]))
    for i, arm in enumerate(branches(stmt)):
        if i not in selected:
            arm[:] = [dict(stmt, id=next(ids), kind="UndefinedBehavior")]
    return source


def return_from_loop(arm, after, ids):
    require(arm[-1]["kind"] == {"Break": 0}, "direct loop exit")
    arm[-1:] = clone(after, ids)


def finish_branches(f):
    ids = count(1 + max(x["id"] for x in nodes(f) if "span" in x and isinstance(x.get("id"), int)))

    def distribute(seq, after):
        for j, st in enumerate(seq):
            k = st["kind"]
            if k in ("Return", "UndefinedBehavior", "UnwindResume"):
                require(j == len(seq) - 1, "code after exit")
                return
            if isinstance(k, dict) and "Switch" in k:
                rest = seq[j + 1:]
                if not rest or rest[-1]["kind"] not in ("Return", "UndefinedBehavior", "UnwindResume"):
                    rest += after
                for arm in branches(st):
                    distribute(arm, rest)
                del seq[j + 1:]
                return
        if after:
            seq.extend(clone(after, ids))
            distribute(seq, [])

    distribute(statements(f), [])


def plain(c):
    path = "feelite::syntax::parser::resolve_plain_reference::call"
    key, callback = (f for f in c["fun_decls"] if f and name(f) == path)
    require("declarations[index]" in key["item_meta"]["source_text"] and
            "callbacks[index]" in callback["item_meta"]["source_text"] and
            "Structured" in key["body"] and "Structured" in callback["body"], "lookup predicates")
    callback["body"] = "Opaque"
    mark_row_brackets(c)


def mark_row_brackets(c):
    work = function(c, "bracket_reference")
    require(hashlib.sha256(work["item_meta"]["source_text"].encode()).hexdigest() ==
            "b8b8c6d32ffc9f268f50709dd37b779ed5d1e7488fdfc736d777f3b68e929ed4",
            "bracket reference source")
    seq = statements(work)
    _, other_name = branches(seq[45])
    loop = other_name[13]
    choose, = sequence(loop["kind"]["Loop"])
    _, _, variants = cases(c, choose, "core::option::Option")
    require(variants == {"Some": 0}, "bracket visit candidate")
    visit, done = branches(choose)
    require([x["kind"] for x in done] == [{"Break": 0}] and
            visit[-1]["kind"] == {"Continue": 0}, "bracket visit transfers")
    invoke(c, visit[8], "alloc::vec::index_mut", 45, [46, 47])
    comparison, cmp = visit[18]["kind"]["Assign"]
    require(cmp["BinaryOp"][0] == "Le", "bracket definition depth")
    stop, continue_ = boolean_test(visit[19], comparison)
    require(stop[-1]["kind"] == {"Break": 0} and not continue_, "bracket depth transfer")

    declarations = c["fun_decls"]
    helper = deepcopy(work)
    fid = len(declarations)
    label = {"Ident": ["mark_row_brackets", 0]}
    helper["def_id"] = fid
    helper["item_meta"]["name"][-1] = label
    helper["item_meta"]["source_text"] = None
    for key in ("short_names", "item_names"):
        before, = [r for r in c[key] if r["key"] == {"Fun": work["def_id"]}]
        c[key].append({"key": {"Fun": fid}, "value": [*before["value"][:-1], label]})
    fields = helper["body"]["Structured"]["locals"]
    slots = fields["locals"]
    original_slots = work["body"]["Structured"]["locals"]["locals"]
    unit = {"Untagged": {"Adt": {"id": 0, "generics": {
        "regions": [], "types": [], "const_generics": [], "trait_refs": []}, "builtin": "Tuple"}}}
    require(slots[0]["index"] == 0 and [slots[i]["name"] for i in (1, 4, 41)] ==
            ["self", "definition_depth", "candidate"], "bracket loop state")
    slots[0]["ty"] = unit
    fields["arg_count"] = 3
    helper["signature"]["inputs"][1:] = [deepcopy(slots[i]["ty"]) for i in (4, 41)]
    helper["signature"]["output"] = deepcopy(unit)
    require(not any("Body" in t for t in nodes(helper["signature"])), "bracket loop signature")
    ids = fresh_ids(c)

    def place(table, i):
        require(table[i]["index"] == i, "bracket loop local")
        return {"kind": {"Local": i}, "ty": table[i]["ty"]}

    def at(source, kind):
        return dict(source, id=next(ids), kind=kind)

    regions = [original_slots[1]["ty"]["Untagged"]["Ref"][1]["Untagged"]["Adt"]["generics"]["regions"][0],
               original_slots[1]["ty"]["Untagged"]["Ref"][0],
               original_slots[2]["ty"]["Untagged"]["Ref"][0]]
    ref = {"kind": {"Fun": fid}, "generics": {
        "regions": regions, "types": [], "const_generics": [], "trait_refs": []}}
    call = deepcopy(visit[8]["kind"]["Call"])
    call["call"]["func"] = {"Regular": ref}
    call["on_unwind"]["statements"] = [at(loop, "UnwindResume")]
    _, depth_place = copied(visit[17])
    require(local(depth_place) == 4, "bracket loop depth")
    copy_depth = visit[17]["kind"]["Assign"][1]["Use"][0]

    def invoke_loop(dest, parser, candidate):
        operation = deepcopy(call)
        operation["dest"] = dest
        operation["call"]["args"] = [{"Move": parser}, copy_depth, {"Move": candidate}]
        return at(loop, {"Call": operation})

    original_choice = deepcopy(choose)
    selected, ended = branches(original_choice)
    stopped, _ = branches(selected[19])
    return_unit = {"Assign": [place(slots, 0), {"Aggregate": [{"Adt": [unit["Untagged"]["Adt"], None, None]}, []]}]}
    for branch in (stopped, ended):
        branch[-1:] = [at(loop, return_unit), at(loop, "Return")]
    selected[-1:] = [invoke_loop(place(slots, 0), place(slots, 1), place(slots, 41)),
                     at(loop, "Return")]
    body = clone([at(loop, {"StorageLive": 0}), original_choice], ids)
    for left, right in ((2, 4), (3, 41)):
        slots[left], slots[right] = slots[right], slots[left]
        slots[left]["index"], slots[right]["index"] = left, right
        for row in nodes(body):
            for key in ("Local", "StorageLive", "StorageDead"):
                if row.get(key) in (left, right):
                    row[key] = left + right - row[key]
    helper["body"]["Structured"]["body"]["statements"] = body
    declarations.append(helper)
    order = c["ordered_decls"]
    order.insert(order.index({"Fun": {"NonRec": work["def_id"]}}), {"Fun": {"Rec": [fid]}})

    result = len(original_slots)
    original_slots.append(dict(original_slots[0], index=result, name=None, ty=unit))
    parser = len(original_slots)
    original_slots.append(dict(original_slots[1], index=parser, name=None))
    parser_place = place(original_slots, parser)
    _, bracket_place = ref_to(visit[5], "Mut")
    deref = projection(bracket_place, {"Field": [None, 13]})
    require(slot_from(deref, ["Deref"]) == 1, "bracket table receiver")
    borrow = dict(visit[5]["kind"]["Assign"][1]["Ref"], place=deref)
    other_name[13:14] = [
        at(loop, {"StorageLive": parser}), at(loop, {"StorageLive": result}),
        at(loop, {"Assign": [parser_place, {"Ref": borrow}]}),
        invoke_loop(place(original_slots, result), parser_place, place(original_slots, 41)),
        at(loop, {"StorageDead": result}), at(loop, {"StorageDead": parser}),
    ]


def parse_declared(c):
    seq = statements(function(c, "parse_declared"))
    flow = seq[60]
    _, _, arms = cases(c, flow, "core::ops::control_flow::ControlFlow")
    require(arms == {"Continue": 0, "Break": 1}, "declared expression result")
    parsed, _ = branches(flow)
    call(c, parsed[11], "feelite::syntax::parser::current")
    test = parsed[16]
    _, _, labels = cases(c, test, "feelite::syntax::token::TokenKind")
    require(labels == {"Eof": 0} and test["kind"]["Switch"]["data"]["fallback"] == 1, "EOF recognition")
    yes, no = branches(test)
    flag = yes[0]["kind"]["Assign"][0]
    for arm, expected in ((yes, True), (no, False)):
        require(len(arm) == 1 and arm[0]["kind"] == {"Assign": [flag, {"Use": [
            {"Const": scalar("Bool", {"Bool": expected})}, "Yes"]}]}, "EOF flag")
    require(sum(x.get("Local") == local(flag) for x in nodes(parsed)) == 3, "EOF flag users")
    accept, fail = boolean_test(parsed[17], flag)
    yes[:] = accept
    no[:] = fail
    del parsed[17]


def action(c):
    seq = statements(function(c, "tail_action"))
    call(c, seq[25], "feelite::syntax::parser::current")
    isolate(c, seq[36], "feelite::syntax::token::TokenKind", ["Operator"], ["Eof"])


def tail(c):
    path = "entry::tail_until_invocation"
    seq = statements(function(c, path))
    step = sequence(seq[15]["kind"]["Loop"])
    require(len(seq) == 27 and len(step) == 81, "tail loop")
    expr_kind = "feelite::syntax::ast::ExprKind"
    _, _, base = cases(c, seq[6], expr_kind)
    require(base == {"RowName": 0}, "row-name base")
    reject(branches(seq[6])[0])
    isolate(c, seq[12], expr_kind, ["Host"], ["Number", "Binary"])
    call(c, step[7], "feelite::syntax::parser::tail_action")
    _, _, flow = cases(c, step[12], "core::ops::control_flow::ControlFlow")
    require(flow == {"Continue": 0, "Break": 1}, "tail result")
    _, _, stop = cases(c, step[22], "feelite::syntax::parser::TailAction")
    require(stop == {"Stop": 0} and len(branches(step[22])) == 2, "tail extension")
    stopped = branches(step[22])[0][0]["kind"]["Assign"][0]
    for arm, expected in zip(branches(step[22]), (True, False), strict=True):
        require([s["kind"] for s in arm] == [{"Assign": [stopped, {"Use": [
            {"Const": scalar("Bool", {"Bool": expected})}, "Yes"]}]}], "stop flag")
    extended, rhs = step[23]["kind"]["Assign"]
    require(rhs == {"UnaryOp": ["Not", {"Move": stopped}]}, "extension flag")
    extension, extension_flag = copied(step[27])
    require(extension_flag == extended, "extended function guard")
    on_extension, skipped = boolean_test(step[28], extension)
    require(not skipped and len(on_extension) == 4, "guarded function definition")
    _, _, kinds = cases(c, on_extension[2], "feelite::syntax::ast::ExprKind")
    require(kinds == {"Function": 0} and len(branches(on_extension[2])) == 2, "function definition")
    declaration, _ = boolean_test(on_extension[3], branches(on_extension[2])[0][0]["kind"]["Assign"][0])
    reject(declaration)
    extension, extension_flag = copied(step[32])
    require(extension_flag == extended, "extended context guard")
    on_extension, skipped = boolean_test(step[33], extension)
    require(not skipped and len(on_extension) == 2, "guarded outermost context")
    source, _, opt = cases(c, on_extension[1], "core::option::Option")
    require(opt == {"Some": 0} and len(branches(on_extension[1])) == 2 and
            slot_from(source, [[None, 9], "Deref"]) == 1, "function outside the outermost context")
    reject(branches(on_extension[1])[0])
    choices = step[35]
    _, _, labels = cases(c, choices, "feelite::syntax::parser::TailAction")
    isolate(c, choices, "feelite::syntax::parser::TailAction", ["Stop", "Infix"])
    accepted = branches(choices)
    invoke(c, accepted[labels["Infix"]][8], "feelite::syntax::parser::bump", 93, [94])
    ids = fresh_ids(c)
    for arm in (branches(step[12])[1], accepted[labels["Stop"]], accepted[labels["Infix"]]):
        return_from_loop(arm, seq[16:], ids)
    seq[15:] = step[:36]
    for fn in c["fun_decls"]:
        if fn and name(fn).startswith("feelite::syntax::parser::" + path + "::call"):
            fn["body"] = "Opaque"


def slot_from(place, fields):
    for key in fields:
        place = projection(place, "Deref" if key == "Deref" else {"Field": key})
    return local(place)


def ensure_call(c, row, path, result, args, receiver):
    invoke(c, row[1], path, result, args)
    dest, place = ref_to(row[0], "TwoPhaseMut")
    require(local(dest) == args[0] and local(place) == receiver, path + " receiver")


def frame_state(c, inner, push, finish, again):
    ensure_call(c, (push[24], push[50]), "alloc::vec::push", 260, [261, 262], 2)
    ensure_call(c, (finish[12], finish[13]), "alloc::vec::pop", 290, [291], 2)
    invoke(c, finish[33], "feelite::syntax::parser::entry::resume_expression", 295, [296, 297, 298])
    invoke(c, inner[10], "feelite::syntax::parser::entry::tail_until_invocation", 239, [240, 241, 242])
    moved(inner[7], 241, 235)
    target, minimum = copied(inner[9])
    require((local(target), local(minimum)) == (242, 3), "live right precedence")
    dest, old = copied(push[42])
    require((local(dest), local(old)) == (268, 3), "frame precedence")
    saved, stop = copied(push[44])
    require(local(saved) == 269 and slot_from(stop, [[None, 7], "Deref"]) == 1, "saved expression stop")
    frame, init = push[45]["kind"]["Assign"]
    kind, values = init["Aggregate"]
    record = c["type_decls"][kind["Adt"][0]["id"]]
    require(local(frame) == 262 and name(record) == "feelite::syntax::parser::entry::ExpressionFrame" and
            [local(x["Move"]) for x in values] == [263, 268, 269], "frame fields")
    child, binding = copied(push[55])
    inc, add = push[56]["kind"]["Assign"]
    op, lhs, rhs = add["BinaryOp"]
    require(local(binding) == 250 and child == lhs["Copy"][0] and local(inc) == 271 and
            op == {"Add": "Panic"} and rhs["Const"]["Untagged"]["kind"] ==
            {"Integer": {"Unsigned": ["U8", "1"]}}, "right binding increment")
    moved(push[57], 3, 271)
    stop, old = copied(finish[21])
    dest, used = finish[22]["kind"]["Assign"]
    require(slot_from(old, [[None, 2]]) == 289 and slot_from(dest, [[None, 7], "Deref"]) == 1 and
            used == {"Use": [{"Move": stop}, "Yes"]}, "restored expression stop")
    moved(again[5], 235, 303)
    value, previous = copied(again[9])
    require(local(value) == 304 and slot_from(previous, [[None, 1]]) == 289, "popped precedence")
    require(isinstance(again[10]["kind"], dict) and "Assign" in again[10]["kind"], "parent precedence restore")
    moved(again[10], 3, 304)


def expression(c):
    work = function(c, "entry::expression")
    seq = statements(work)
    outer = sequence(seq[9]["kind"]["Loop"])
    ready = branches(outer[19])[0]
    inner = sequence(ready[9]["kind"]["Loop"])
    finish, _, push = branches(inner[22])
    again, _ = branches(finish[45])
    resume = statements(function(c, "entry::resume_expression"))
    require((len(seq), len(outer), len(ready), len(inner), len(finish), len(again), len(push)) ==
            (19, 24, 17, 23, 46, 23, 78), "expression loops")
    invoke(c, seq[4], "alloc::vec::new", 2, [])
    invoke(c, outer[5], "feelite::syntax::parser::entry::expression_head", 6, [7])
    moved(ready[7], 235, 11)
    frame_state(c, inner, push, finish, again)
    for stmt in (outer[9], inner[16], finish[39]):
        _, _, labels = cases(c, stmt, "core::ops::control_flow::ControlFlow")
        require(labels == {"Continue": 0, "Break": 1} and not branches(stmt)[0], "fallible expression")
    _, _, labels = cases(c, finish[15], "core::option::Option")
    require(labels == {"Some": 0} and not branches(finish[15])[0], "frame presence")
    entry = "feelite::syntax::parser::entry::"
    isolate(c, resume[6], entry + "PendingHead", ["Infix"])
    scrutinee, _, labels = cases(c, outer[19], entry + "Head")
    require(local(scrutinee) == 4 and labels["Ready"] == 0 and
            labels["Function"] == 1, "function-only head guard")
    function_head = branches(outer[19])[labels["Function"]]
    require(len(function_head) == 140, "function head layout")
    call(c, function_head[6], "feelite::syntax::parser::current")
    _, _, tokens = cases(c, function_head[9], "feelite::syntax::token::TokenKind")
    require(tokens == {"Open": 0}, "function open token")
    invoke(c, function_head[25], entry + "outermost_entry_key", 69, [70, 71])
    _, _, keys = cases(c, function_head[28], "core::option::Option")
    require(keys == {"Some": 0}, "outermost entry key guard")
    invoke(c, function_head[52], "feelite::syntax::parser::find_ordered_name", 77, [78, 80])
    guard = invoke(c, function_head[56], "core::result::is_ok", 75, [76])
    conflict, absent = boolean_test(function_head[57], guard)
    require(len(conflict) == 38 and len(absent) == 2, "declared input collision guard")
    call(c, function_head[80], "feelite::syntax::parser::function_formals")
    lookup = "feelite::syntax::parser::find_ordered_name"
    def lookups(block):
        return sum(1 for row in nodes(block) if "Call" in row and
                   (ref := row["Call"]["call"]["func"].get("Regular")) is not None and
                   (fid := ref["kind"].get("Fun")) is not None and name(c["fun_decls"][fid]) == lookup)
    require(lookups(function_head) == lookups(seq) == 1,
            "declared input collision confined to excluded function head")
    isolate(c, outer[19], entry + "Head", ["Ready"])
    isolate(c, inner[22], entry + "TailProgress", ["Finished", "Infix"])
    isolate(c, finish[45], entry + "Resume", ["Complete"])
    isolate(c, push[18], "feelite::syntax::parser::Infix", [], ["Operator"])
    flag, = branches(push[18])[1]
    dest, rhs = flag["kind"]["Assign"]
    require(rhs == {"Use": [{"Const": scalar("Bool", {"Bool": False})}, "Yes"]}, "operator membership")
    membership, other = boolean_test(push[19], dest)
    require(not other, "non-membership path")
    reject(membership)
    require(again[-1]["kind"] == {"Continue": 0} and push[-1]["kind"] == {"Continue": 1} and
            ready[-1]["kind"] == {"Break": 0} and outer[-1]["kind"] == {"Continue": 0} and
            seq[-1]["kind"] == "Return", "expression loop targets")
    for part in (seq[:3], [outer[0], outer[18]], ready[10:-1], seq[10:-1]):
        require(all(isinstance(x["kind"], dict) and set(x["kind"]) <=
                    {"StorageLive", "StorageDead", "Drop"} for x in part), "expression loop cleanup")

    fn = c["fun_decls"]
    head_id, tail_id = len(fn), len(fn) + 1
    slots = work["body"]["Structured"]["locals"]["locals"]
    ids = fresh_ids(c)
    sig = slots[1]["ty"]["Untagged"]["Ref"]
    regions = [sig[1]["Untagged"]["Adt"]["generics"]["regions"][0], sig[0]]

    def place(i):
        require(slots[i]["index"] == i, "expression local index")
        return {"kind": {"Local": i}, "ty": slots[i]["ty"]}

    def arguments(which):
        return [1, 2, 3, 235] if which == tail_id else [1, 2, 3]

    def edge(stmt, which, after):
        send = deepcopy(seq[4]["kind"]["Call"])
        params = {"regions": regions, "types": [], "const_generics": [], "trait_refs": []}
        send["call"]["func"]["Regular"] = {"kind": {"Fun": which}, "generics": params}
        send["call"]["args"] = [{"Move": place(i)} for i in arguments(which)]
        send["dest"] = place(0)
        send["on_unwind"]["statements"][:0] = deepcopy([x for x in after[:-2] if "StorageDead" in x["kind"]])
        return [dict(stmt, kind={"Call": send}), *deepcopy(after)]

    def link(which, path, steps):
        key = {"Fun": which}
        label = {"Ident": [path, 0]}
        for k in ("short_names", "item_names"):
            old, = [r for r in c[k] if r["key"] == {"Fun": work["def_id"]}]
            c[k].append({"key": key, "value": [*old["value"][:-1], label]})
        item = deepcopy(work)
        item["def_id"] = which
        item["item_meta"]["name"][-1] = label
        item["item_meta"]["source_text"] = None
        fields = item["body"]["Structured"]["locals"]
        inputs = item["signature"]["inputs"]
        require(len(inputs) == 1, "expression parser argument")
        for i in arguments(which)[1:]:
            ty = deepcopy(slots[i]["ty"])
            for x in nodes(ty):
                if "Body" in x:
                    x.clear()
                    x.update({"Var": {"Free": 0}})
            inputs.append(ty)
        fields["arg_count"] = len(inputs)
        body = clone(steps, ids)
        if which == tail_id:
            locals_ = fields["locals"]
            locals_[4], locals_[235] = locals_[235], locals_[4]
            for i in (4, 235):
                locals_[i]["index"] = i
            for x in nodes(body):
                for k in ("Local", "StorageLive", "StorageDead"):
                    if x.get(k) in (4, 235):
                        x[k] = 4 if x[k] == 235 else 235
        item["body"]["Structured"]["body"]["statements"] = body
        fn.append(item)

    end = seq[10:]
    done = ready[10:-1] + end
    restart = ready[11:-1] + end
    return_from_loop(branches(outer[9])[1], end, ids)
    for row in (inner[16], finish[15], finish[39]):
        return_from_loop(branches(row)[1], done, ids)
    again[-1:] = edge(again[-1], tail_id, restart)
    push[-1:] = edge(push[-1], head_id, end[1:])
    ready[9:] = edge(ready[9], tail_id, restart)
    link(head_id, "arithmetic_head", seq[:3] + outer[:20])
    link(tail_id, "arithmetic_tail", seq[:3] + [outer[0], outer[18]] + inner)
    seq[9:] = clone(edge(seq[9], head_id, end[1:]), ids)
    idx = c["ordered_decls"].index({"Fun": {"NonRec": work["def_id"]}})
    c["ordered_decls"].insert(idx, {"Fun": {"Rec": [head_id, tail_id]}})


def function_item(c, target, calls, uses, occurrence_count):
    require(c["type_decls"][0]["item_meta"]["name"] == [{"Builtin": [{"Tuple": 0}, 0]}], "unit type")
    empty = {"regions": [], "types": [], "const_generics": [], "trait_refs": []}
    unit = {"Untagged": {"Adt": {"id": 0, "generics": empty, "builtin": "Tuple"}}}
    items = [row for row in nodes(c) if "FnDef" in row]
    require(len(items) == occurrence_count, target + " references")
    for row in items:
        record = row["FnDef"]
        item = record.get("skip_binder", record)
        item_id = item["kind"]["Fun"]
        require(set(row) == {"FnDef"} and name(c["fun_decls"][item_id]) == target, "function item")
        row.clear()
        if "skip_binder" in record:
            row.update(deepcopy(unit["Untagged"]))
        else:
            row.update(Adt=[None, []])
    ids = fresh_ids(c)
    for fn, expected in uses:
        slots = fn["body"]["Structured"]["locals"]["locals"]
        n = len(slots)
        slots.append(dict(slots[0], name=None, index=n, ty=unit))
        place = {"kind": {"Local": n}, "ty": unit}
        init = {"Assign": [place, {"Aggregate": [{"Adt": [unit["Untagged"]["Adt"], None, None]}, []]}]}
        seen = 0
        for block in list(nodes(fn["body"])):
            seq = block.get("statements", [])
            for i in reversed(range(len(seq))):
                stmt = seq[i]
                if not isinstance(stmt["kind"], dict) or "Call" not in stmt["kind"]:
                    continue
                method = stmt["kind"]["Call"]["call"]
                callee = method["func"]["Regular"]["kind"].get("Fun")
                if callee is None or name(c["fun_decls"][callee]) != calls:
                    continue
                require(method["args"][-1] == {"Const": {"Untagged": {"kind": {"Adt": [None, []]}, "ty": unit}}},
                        "mapped function literal")
                method["args"][-1] = {"Move": place}
                seq[i:i + 1] = [dict(stmt, id=next(ids), kind={"StorageLive": n}),
                                dict(stmt, id=next(ids), kind=init), stmt,
                                dict(stmt, id=next(ids), kind={"StorageDead": n})]
                seen += 1
        require(seen == expected, "number of " + calls + " sites")


def compiled(c):
    fn = c["fun_decls"]
    parse_input = declared(c, "fun_decls", "program::parse_input")
    path = "feelite::program::parse_input::call_once"
    scan_error, environment, _ = [f for f in fn if f and name(f) == path]
    function_item(c, "alloc::rcs::arc::from", "core::option::map",
                  [(parse_input, 1), (scan_error, 1)], 21)
    sig = environment["signature"]
    refs = [q["Ref"] for q in nodes([sig["inputs"], sig["output"]]) if "Ref" in q]
    require([(r[0], r[2]) for r in refs] == [({"Var": {"Free": i}}, "Shared") for i in range(3, 7)],
            "shared environment views")
    seq = statements(environment)
    env, arg = seq[2]["kind"]["Assign"]
    require(local(env) == 3 and slot_from(arg["Use"][0]["Move"], [[None, 0]]) == 2,
            "only environment argument")
    fields = []
    for row, index in ((7, 0), (14, 1), (21, 3)):
        dst, src = ref_to(seq[row - 1], "Shared")
        require(slot_from(src, [[None, index], "Deref"]) == local(env), "borrowed environment field")
        result = invoke(c, seq[row], "alloc::rcs::arc::as_ref", local(dst) - 1, [local(dst)])
        part, view = ref_to(seq[row + 1], "Shared")
        require(projection(view, "Deref") == result, "environment reference")
        fields.append({"Move": part})
    ret, value = seq[24]["kind"]["Assign"]
    require(local(ret) == 0 and value["Aggregate"][1] == fields and
            [name(fn[t["Fun"]]) for t in nodes(seq) if "Fun" in t] == ["alloc::rcs::arc::as_ref"] * 3,
            "environment names, shapes and callbacks")
    for ref in refs[1:]:
        ref[0] = deepcopy(refs[0][0])


def options(c):
    fn = c["fun_decls"]
    check = declared(c, "fun_decls", "compile_options::check_source_options")
    require(name(fn[38]) == name(fn[39]) == "feelite::compile_options::check_source_options::call_once",
            "source decoding closures")
    function_item(c, "alloc::rcs::arc::from", "core::option::map", [(check, 1), (fn[39], 1)], 21)
    label = branches(statements(check)[11])[1]
    require(label[11]["kind"] == {"StorageLive": 16} and label[14]["kind"] == {"StorageDead": 16},
            "label closure lifetime")
    tmp, invalid = ref_to(label[12], "Shared")
    dest, init = label[13]["kind"]["Assign"]
    record, captures = init["Aggregate"]
    closure = c["type_decls"][record["Adt"][0]["id"]]
    require(local(invalid) == 3 and local(tmp) == 16 and local(dest) == 15 and captures == [{"Move": tmp}] and
            len(closure["kind"]["Struct"]) == 1 and closure["item_meta"]["name"][-1] == {"Builtin": ["Closure", 1]} and
            closure["item_meta"]["source_text"] == fn[38]["item_meta"]["source_text"], "invalid label handler")
    invoke(c, label[15], "core::result::map_err", 12, [13, 15])
    reject(statements(fn[38]))
    closure["kind"]["Struct"] = []
    captures.clear()
    del label[14]
    del label[11:13]


def reference(c):
    f = function(c, "prepare_reference")
    seq = statements(f)
    token = declared(c, "type_decls", "syntax::token::TokenKind")
    word, = [i for i, v in enumerate(token["kind"]["Enum"]) if v["name"] == "Word"]
    tail_id = declared(c, "fun_decls", "syntax::token::tail")["def_id"]

    def tails(part):
        return sum(q.get("Fun") == tail_id for q in nodes(part))

    total = tails(seq)
    require(total == 6, "multiword lookahead sites")
    selected = []
    for obj in nodes(seq):
        block = obj.get("statements", [])
        for j, stmt in enumerate(block):
            if not isinstance(stmt["kind"], dict) or "Switch" not in stmt["kind"]:
                continue
            switch = stmt["kind"]["Switch"]
            labels = [v["Discriminant"] for v in nodes(switch["data"]["branches"]) if "Discriminant" in v]
            if len(labels) != 1 or labels[0][1] != word or labels[0][0]["id"] != token["def_id"]:
                continue
            _, _, match = cases(c, stmt, "feelite::syntax::token::TokenKind")
            require(match == {"Word": 0} and switch["data"]["fallback"] == 1, "word fallback")
            outputs = []
            for arm, expected in zip(branches(stmt), [True, False], strict=True):
                assign, = arm
                dst, what = assign["kind"]["Assign"]
                require(what["Use"][0]["Const"]["Untagged"]["kind"] == {"Bool": expected}, "word detection")
                outputs.append(dst)
            require(outputs[0] == outputs[1], "word test result")
            yes, no = boolean_test(block[j + 1], outputs[0])
            require(tails(yes) == 1 and not tails(no), "word continuation")
            selected.append(yes)
    require(len(selected) == total, "multiword guards")
    for arm in selected:
        reject(arm)
    require(not tails(seq), "single word reference")
    current = invoke(c, seq[8], "feelite::syntax::names::reference_name", 4, [5])
    source, _, labels = cases(c, seq[11], "core::option::Option")
    require(source == current and labels == {"Some": 0}, "reserved reference")
    reject(branches(seq[11])[0])
    finish_branches(f)


def head(c):
    f = function(c, "entry::expression_head")
    entry = "feelite::syntax::parser::entry::Head::"
    ready, = [fn for fn in c["fun_decls"] if fn and name(fn) == entry + "Ready"]
    apply, = [fn for fn in c["fun_decls"] if fn and name(fn) == entry + "call_once"]
    require(apply["signature"]["inputs"][0]["Untagged"]["FnDef"]["skip_binder"]["kind"] ==
            {"Fun": ready["def_id"]} and not any(q.get("Local") == 1 for q in nodes(statements(apply))) and
            [q["Fun"] for q in nodes(statements(apply)) if "Fun" in q] == [ready["def_id"]], "ready constructor")
    function_item(c, entry + "Ready", "core::result::map", [(f, 2)], 22)
    invoke(c, statements(f)[14], "feelite::syntax::parser::current", 2, [3])
    tests = {8, 10, 16, 18, 23, 28, 39, 37, 35, 58, 78, 84}
    observed = Counter()
    for obj in list(nodes(f["body"])):
        if "Switch" not in obj:
            continue
        switch = obj["Switch"]
        test = switch["data"]
        if "Value" in test["scrutinee"]:
            place = test["scrutinee"]["Value"]["Move"]
            key = local(place)
            if key in tests:
                yes, no = boolean_test({"kind": obj}, place)
                reject(yes)
                observed[key] += 1
                if key == 84:
                    invoke(c, no[4], "feelite::syntax::parser::bump", 86, [87])
                    invoke(c, no[16], "feelite::syntax::parser::prepare_reference", 90, [91, 92, 93])
                    label, source = copied(no[15])
                    require(local(label) == 93 and slot_from(source, [[None, 1]]) == 2, "word span")
            continue
        disc = test["scrutinee"]["Discriminant"]["ty"]["Untagged"]["Adt"]
        enum = c["type_decls"][disc["id"]]
        label = name(enum)
        if label == "feelite::syntax::token::TokenKind":
            (literal, i), = test["branches"]
            key, idx = literal["Untagged"]["kind"]["Discriminant"]
            require(key["id"] == disc["id"], "token match")
            variant = enum["kind"]["Enum"][idx]["name"]
            if variant != "Word":
                require(variant in ("OpenList", "OpenContext", "Open", "DotDot", "Operator"), "non-word token")
                reject(sequence(switch["branches"][i]))
        elif label == "feelite::syntax::parser::ReferenceAction":
            for literal, i in test["branches"]:
                key, idx = literal["Untagged"]["kind"]["Discriminant"]
                require(key["id"] == disc["id"], "reference match")
                if enum["kind"]["Enum"][idx]["name"] != "Finished":
                    reject(sequence(switch["branches"][i]))
        elif label == "core::option::Option" and local(test["scrutinee"]["Discriminant"]) == 33:
            (literal, i), = test["branches"]
            require(literal["Untagged"]["kind"]["Discriminant"][1] == 1, "negated expression")
            reject(sequence(switch["branches"][i]))
    require(observed == Counter(tests), "expression head guards")
    finish_branches(f)


if __name__ == "__main__":
    src, dst = map(Path, sys.argv[1:])
    data = json.loads(src.read_text())
    steps = {"PlainProbe": plain, "TailProbe": tail, "ActionProbe": action, "DeclaredProbe": parse_declared,
             "ReferenceProbe": reference, "HeadProbe": head, "FlowProbe": expression,
             "OptionsProbe": options, "CompiledProbe": compiled}
    steps[src.stem](data["translated"])
    dst.write_text(json.dumps(data))
