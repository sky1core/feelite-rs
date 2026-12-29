# SPDX-License-Identifier: Apache-2.0
from copy import deepcopy
import json
import sys
from pathlib import Path

from syntax_llbc import (call, clone, copied, fresh_ids, invoke, local, name, nodes, projection,
                         ref_to, require, sequence, statements, variants)


def kinds(seq):
    return [x["kind"] for x in seq]


def check_exit(c, f, before, step, after, it, number):
    switch = step[7]["kind"]["Switch"]
    data = switch["data"]
    operand, ty, tags = variants(c, data, "core::option::Option")
    read, _, _ = call(c, step[5], "core::iter::adapters::filter_map::next")
    require(tags == ["None", "Some"] and operand == read["dest"] and local(operand) == it + 1
            and data["fallback"] is None and
            [(k["Untagged"]["kind"]["Discriminant"], n) for k, n in data["branches"]]
            == [([ty, 0], 0), ([ty, 1], 1)], "extremum next arms")
    require(kinds(before) == [{"StorageLive": i} for i in ([0, 29] if number else [0])],
            "extremum return storage")
    dest, src = ref_to(after[4], "Shared")
    require(local(dest) == 0 and local(projection(src, "Deref")) == 4, "return best by shared reference")
    sig = f["signature"]
    first = sig["inputs"][1]["Untagged"]["Ref"]
    tail = sig["inputs"][2]["Untagged"]["Ref"]
    require(first[0] == tail[0] and first[2] == tail[2] == "Shared", "extremum input lifetimes")
    transfers = [x["kind"] for x in nodes(step) if "span" in x and
                 (x.get("kind") == "Return" or (isinstance(x.get("kind"), dict)
                  and x["kind"].keys() & {"Break", "Continue", "Loop"}))]
    require(transfers == [{"Break": 0}, {"Continue": 0}], "only next can exit the loop")


def projection_lifetime(c, project):
    sig = project["signature"]
    item, = sig["inputs"][1]["Untagged"]["Adt"]["generics"]["types"]
    selected, = sig["output"]["Untagged"]["Adt"]["generics"]["types"]
    source, _, shared = item["Untagged"]["Ref"]
    target, _, borrow = selected["Untagged"]["Ref"]
    require(source == {"Var": {"Free": 1}} and target == {"Var": {"Free": 2}}
            and shared == borrow == "Shared", "projection input and output lifetimes")
    target.update(source)


def link_projection(c, path):
    def method(suffix):
        f, = (f for f in c["fun_decls"] if f and name(f) == path + "::" + suffix)
        return f

    project = method("call_mut")
    once = method("call_once")
    closure = project["signature"]["inputs"][0]["Untagged"]["Ref"][1]
    require(c["type_decls"][closure["Untagged"]["Adt"]["id"]]["kind"] == {"Struct": []},
            "stateless string projection")
    seq = statements(project)
    dest, use = seq[2]["kind"]["Assign"]
    from_tuple, mode = use["Use"]
    require(local(dest) == 3 and mode == "No"
            and local(projection(from_tuple["Move"], {"Field": [None, 0]})) == 2, "projection input")
    match = seq[3]["kind"]["Switch"]
    data = match["data"]
    scrutinee, ty, tags = variants(c, data, "feelite::value::Value")
    case, = data["branches"]
    found, missing = map(sequence, match["branches"])
    require(local(projection(scrutinee, "Deref")) == 3 and tags[1] == "String"
            and case[0]["Untagged"]["kind"]["Discriminant"] == [ty, 1] and case[1] == 0
            and data["fallback"] == 1 and not found, "match the string variant")
    dest, src = ref_to(seq[5], "Shared")
    require(local(dest) == 4 and local(projection(projection(src, {"Field": [1, 0]}), "Deref")) == 3,
            "borrow the string field")
    dest, src = copied(seq[7])
    require(local(dest) == 5 and local(src) == 4, "copy field reference")
    for stmt, tag, inputs in ((seq[8], 1, [5]), (missing[0], 0, [])):
        dest, expr = stmt["kind"]["Assign"]
        constructor, args = expr["Aggregate"]
        require(local(dest) == 0 and name(c["type_decls"][constructor["Adt"][0]["id"]]) == "core::option::Option"
                and constructor["Adt"][1] == tag and [local(x["Move"]) for x in args] == inputs,
                "projection returns the borrowed field or None")
    cleanup = [{"StorageDead": i} for i in (3, 2, 1)] + ["Return"]
    require(kinds(seq[:2] + [seq[4], seq[6]]) == [{"StorageLive": i} for i in (0, 3, 4, 5)]
            and kinds(seq[9:]) == [{"StorageDead": 5}, {"StorageDead": 4}] + cleanup
            and kinds(missing[1:]) == cleanup, "projection paths")
    wrapper = statements(once)
    dest, src = ref_to(wrapper[2], "Mut")
    require(kinds(wrapper[:2]) == [{"StorageLive": 0}, {"StorageLive": 3}] and local(dest) == 3
            and local(src) == 1 and kinds(wrapper[4:]) == cleanup, "projection wrapper")
    invoke(c, wrapper[3], path + "::call_mut", 0, [3, 2])
    for f in (project, once):
        projection_lifetime(c, f)


def next_extremum(c, f, number, ids):
    fs = c["fun_decls"]
    seq = statements(f)
    index, it = (27, 11) if number else (20, 10)
    step = deepcopy(seq[index]["kind"]["Loop"]["statements"])
    after = seq[index + 1:]
    done, some = step[7]["kind"]["Switch"]["branches"]
    require(len(step) == (46 if number else 38) and step[-1]["kind"] == {"Continue": 0}
            and [x["kind"] for x in done["statements"]] == [{"Break": 0}] and not some["statements"],
            "extremum loop exits")
    require([x["kind"] for x in after[:4]] ==
            [{"StorageDead": i} for i in (it + 3, it + 1, it, 7 if number else 5)]
            and [x["kind"] for x in after[5:]] ==
            [{"StorageDead": i} for i in ([5, 4, 29, 3, 2, 1] if number else [4, 3, 2, 1])] + ["Return"],
            "extremum cleanup")
    require(len(f["generics"]["regions"]) == 1 and f["signature"]["inputs"][1] == f["signature"]["output"],
            "shared extremum output")
    before = seq[:2 if number else 1]
    check_exit(c, f, before, step, after, it, number)
    work = deepcopy(f)
    work["def_id"] = len(fs)
    method = {"Ident": [name(f).split("::")[-1] + "_next", 0]}
    work["item_meta"]["name"][-1] = method
    work["item_meta"]["source_text"] = None
    ident = {"Fun": work["def_id"]}
    for key in ("short_names", "item_names"):
        row, = (r for r in c[key] if r["key"] == {"Fun": f["def_id"]})
        c[key].append({"key": ident, "value": [*row["value"][:-1], method]})
    pos = c["ordered_decls"].index({"Fun": {"NonRec": f["def_id"]}})
    c["ordered_decls"].insert(pos, {"Fun": {"Rec": [work["def_id"]]}})
    fs.append(work)
    fields = work["body"]["Structured"]["locals"]
    slots = fields["locals"]
    require([slots[i]["name"] for i in (1, 2, 3, 4, it)] == ["direction", "first", "tail", "best", "iter"],
            "extremum parameters")
    param = deepcopy(slots[it]["ty"])
    region = work["signature"]["inputs"][1]["Untagged"]["Ref"][0]
    origins = [x for x in nodes(param) if "Body" in x]
    require(len(origins) == (1 if number else 4) and region == {"Var": {"Free": 0}},
            "extremum iterator lifetimes")
    for x in origins:
        x.clear()
        x.update(region)
    parameters = (1, 4, 5, it) if number else (1, 4, it)
    signature = work["signature"]["inputs"]
    if number:
        operand = deepcopy(slots[5]["ty"])
        adt = operand["Untagged"]["Adt"]
        require(name(c["type_decls"][adt["id"]]) ==
                "feelite_decnum::fixed_exact::normalized::ExactDecimalRef", "cached extremum operand")
        lifetime, = adt["generics"]["regions"]
        require("Body" in lifetime, "cached extremum operand borrow")
        lifetime.clear()
        lifetime.update(region)
        signature[2:] = [operand, param]
    else:
        signature[2] = param
    def place(i):
        return {"kind": {"Local": i}, "ty": slots[i]["ty"]}
    def invoke(stmt):
        template = deepcopy(step[5]["kind"]["Call"])
        call = template["call"]
        call["func"]["Regular"] = {"kind": ident, "generics": {
            "regions": [place(4)["ty"]["Untagged"]["Ref"][0]],
            "types": [], "const_generics": [], "trait_refs": []}}
        call["args"] = [{"Move": place(i)} for i in parameters]
        template["dest"] = place(0)
        return dict(stmt, kind={"Call": template})

    begin = invoke(seq[index])
    again = invoke(step[-1])
    done["statements"] = after[:2] + [after[4]] + after[6:]
    go = before + step[:-1] + [again] + after[6:]
    part = clone(go, ids)
    kept = [0, *parameters, *range(it + 1, 30 if number else 25)]
    for x in nodes(part):
        for key in ("StorageLive", "StorageDead", "Local"):
            if key in x:
                if key == "StorageDead" and x[key] in (2, 3):
                    continue
                x[key] = kept.index(x[key])
    fields["arg_count"] = len(parameters)
    fields["locals"] = [dict(slots[i], index=j) for j, i in enumerate(kept)]
    work["body"]["Structured"]["body"]["statements"] = part
    seq[index:] = clone([begin] + after[2:4] + after[5:], ids)


root = json.loads(Path(sys.argv[1]).read_bytes())
data = root["translated"]
ids = fresh_ids(data)
for numeric in (True, False):
    path = "feelite::eval::builtin_aggregate::" + ("number" if numeric else "string") + "_extremum"
    target, = (f for f in data["fun_decls"] if f and f["src"] == "Normal" and name(f) == path)
    next_extremum(data, target, numeric, ids)

link_projection(data, "feelite::eval::builtin_aggregate::string_extremum")
Path(sys.argv[2]).write_text(json.dumps(root, separators=(",", ":")))
