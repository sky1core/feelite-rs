# SPDX-License-Identifier: Apache-2.0
from copy import deepcopy
import json
from pathlib import Path
import sys

from syntax_llbc import clone, fresh_ids, name, nodes, number_items, require


PREFIX = "feelite::eval::builtin_transcendental::"


def unique(table, path):
    item, = (row for row in table if row and name(row) == path)
    return item


def free(index):
    return {"Var": {"Free": index}}


def restore_captures(c):
    target = PREFIX + "evaluate"
    captures = {d["item_meta"]["name"][-1]["Builtin"][1]: d for d in c["type_decls"]
                if d and name(d) == target and d["item_meta"]["name"][-1].get("Builtin", [None])[0] == "Closure"}
    require(set(captures) == {0, 1, 2}, "diagnostic closures")
    outer = captures[0]
    require(len(outer["generics"]["regions"]) == 8 and not outer["generics"]["outlives"] and
            [n["Free"] for n in nodes(outer["kind"]) if "Free" in n] == [6, 7], "unused capture regions")
    for inner in (captures[1], captures[2]):
        field, = inner["kind"]["Struct"]
        region, ty, mode = field["ty"]["Untagged"]["Ref"]
        closure = ty["Untagged"]["Adt"]
        regions = closure["generics"]["regions"]
        require(mode == "Shared" and region == free(3) and closure["id"] == outer["def_id"] and
                len(inner["generics"]["regions"]) == 9 and
                regions == ["Erased", "Erased", "Erased", *map(free, range(4, 9))], "captured diagnostic function")
        regions[:3] = list(map(free, range(3)))

    functions = c["fun_decls"]
    issue = unique(functions, target + "::call")
    calls = [functions[n["Call"]["call"]["func"]["Regular"]["kind"]["Fun"]]
             for n in nodes(issue["body"]) if "Call" in n]
    require([name(f) for f in calls] == ["feelite::diagnostic::new", "feelite::diagnostic::at_operation",
                                         "feelite::diagnostic::with_cause", "feelite::eval::failure::semantic_stop"],
            "diagnostic construction")
    receiver, args = issue["signature"]["inputs"]
    fields = args["Untagged"]["Adt"]["generics"]["types"]
    require(receiver["Untagged"]["Ref"][1]["Untagged"]["Adt"]["id"] == outer["def_id"] and
            len(fields) == 3, "diagnostic arguments")
    for i in (0, 2):
        param = calls[i]["signature"]["inputs"][1]["Untagged"]["Ref"]
        source = fields[i]["Untagged"]["Ref"]
        require(param[0] == "Static" and param[2] == "Shared" and param[1]["Untagged"]["Adt"]["builtin"] == "Str"
                and source == [free(i + 3), *param[1:]], "static code and cause")
        source[0] = param[0]


def inline_overflow(c, ids):
    functions = c["fun_decls"]
    body = unique(functions, PREFIX + "exp::call_once")["body"]["Structured"]
    constant = unique((g for g in c["global_decls"] if g and g["global_kind"] == "NamedConst"), PREFIX + "OVERFLOW")
    init, args = constant["value"]["Untagged"]["kind"]["Call"]
    source = functions[init["kind"]["Fun"]]
    require(not args and name(source) == name(constant), "overflow constant")
    original = source["body"]["Structured"]
    ret, local, first, pair, finish = original["body"]["statements"]
    temp = original["locals"]["locals"][1]
    lhs, ref = first["kind"]["Assign"]
    out, value = pair["kind"]["Assign"]
    (ty, variant, field), (code, message) = value["Aggregate"][0]["Adt"], value["Aggregate"][1]
    require(ret["kind"] == {"StorageLive": 0} and local["kind"] == {"StorageLive": 1} and
            finish["kind"] == "Return" and len(original["locals"]["locals"]) == 2 and
            lhs["kind"] == {"Local": 1} and out["kind"] == {"Local": 0} and
            ref["Ref"]["kind"] == "Shared" and "Global" in ref["Ref"]["place"]["kind"] and
            code == {"Move": lhs} and "Global" in message["Read"]["kind"] and ty["builtin"] == "Tuple" and
            variant is None and field is None, "pure overflow pair")
    seq = body["body"]["statements"]
    slots = body["locals"]["locals"]
    reads = []
    for i, stmt in enumerate(seq):
        op = stmt["kind"]
        if "Assign" not in op:
            continue
        place, expr = op["Assign"]
        if "Use" not in expr or "Read" not in expr["Use"][0]:
            continue
        read, mode = expr["Use"]
        require(read["Read"]["kind"]["Global"]["id"] == constant["def_id"] and "Local" in place["kind"]
                and mode == "Yes", "overflow read")
        reads.append((i, place))
    require(len(reads) == 2, "overflow projections")
    for i, place in reversed(reads):
        index = len(slots)
        live, borrow, write = clone([local, first, pair], ids)
        slot = deepcopy(temp)
        slot["index"] = index
        for node in nodes([slot, borrow, write]):
            if node.get("Local") == 1:
                node["Local"] = index
            if isinstance(node.get("Body"), int):
                node["Body"] += body["bound_body_regions"]
        body["bound_body_regions"] += original["bound_body_regions"]
        live["kind"]["StorageLive"] = index
        write["kind"]["Assign"][0] = place
        slots.append(slot)
        seq[i:i + 1] = [live, borrow, write]


def prepare(c):
    ids = fresh_ids(c)
    restore_captures(c)
    number_items(c, unique(c["fun_decls"], PREFIX + "evaluate"), ids, maps=3)
    inline_overflow(c, ids)


if __name__ == "__main__":
    source, dest = map(Path, sys.argv[1:])
    data = json.loads(source.read_bytes())
    prepare(data["translated"])
    dest.write_text(json.dumps(data))
