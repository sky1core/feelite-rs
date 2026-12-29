# SPDX-License-Identifier: Apache-2.0
from copy import deepcopy
import json
from pathlib import Path
import runpy
import sys

import syntax_llbc
from syntax_llbc import (
    call, clone, declared, fresh_ids, local, name, nodes, require, scalar, sequence, statements, variants,
)


def switch_sites(body):
    for b in nodes(body):
        for i, stmt in enumerate(b.get("statements", [])):
            k = stmt["kind"]
            if isinstance(k, dict) and "Switch" in k:
                yield sequence(b), i, k["Switch"]


def loop_exits(c, f, fresh):
    body = statements(f)
    _, _, choice = next(switch_sites(f["body"]))
    _, _, cases = variants(c, choice["data"], "feelite::value::Value")
    require(choice["data"]["fallback"] is None and
            [i for _, i in choice["data"]["branches"]] == list(range(len(cases))), "value arms")
    success = body[23:27]
    unit, construct = success[1]["kind"]["Assign"]
    result, ok = success[2]["kind"]["Assign"]
    ty = result["ty"]["Untagged"]["Adt"]
    require(success[0]["kind"] == {"StorageLive": local(unit)} and
            success[3]["kind"] == {"StorageDead": local(unit)} and
            construct["Aggregate"][0]["Adt"][0]["builtin"] == "Tuple" and
            construct["Aggregate"][1] == [] and local(result) == 0 and
            ok == {"Aggregate": [{"Adt": [ty, 0, None]}, [{"Move": unit}]]} and
            [v["name"] for v in c["type_decls"][ty["id"]]["kind"]["Enum"]] == ["Ok", "Err"],
            "successful JSON result")
    for variant in ("List", "Context"):
        seq = sequence(choice["branches"][cases.index(variant)])
        i, = (i for i, st in enumerate(seq) if "Loop" in st["kind"])
        loop = seq[i]["kind"]["Loop"]
        blocks = [sequence(b) for b in nodes(loop) if b.get("statements")]
        done, = (b for b in blocks if b[-1]["kind"] == {"Break": 0})
        fail, = (b for b in blocks if b[-1]["kind"] == "Return")
        residual, _, _ = call(c, fail[4], "core::result::from_residual")
        require(residual["dest"] == result and
                all("StorageDead" in s["kind"] or "Drop" in s["kind"] for s in fail[5:-1]),
                "JSON loop error cleanup")
        drop = seq[i + 1:i + 6]
        kinds = [s["kind"] for s in drop]
        require(len(kinds) == 5 and all("StorageDead" in k for k in kinds), "iterator cleanup")
        start, = (j for j in range(5, len(fail)) if [s["kind"] for s in fail[j:j + 5]] == kinds)
        leave = fail[start + 5:]
        require(all("StorageDead" in s["kind"] for s in leave[:-1]), "JSON return")
        done[-1:-1] = drop + clone(success, fresh)
        fail[start + 5:] = clone(done[-1:], fresh)
        arms = [dict(loop, id=next(fresh), statements=block) for block in ([], leave)]
        data = deepcopy(choice["data"])
        data["scrutinee"] = {"Discriminant": result}
        data["branches"] = data["branches"][:2]
        for label, index in data["branches"]:
            label["Untagged"]["kind"] = {"Discriminant": [ty, index]}
        seq[i + 1:i + 6] = [dict(seq[i], id=next(fresh), kind={"Switch": {"data": data, "branches": arms}})]


def cast_function(c):
    fn, = (d for d in c["fun_decls"] if d and name(d) == "core::char::methods::len_utf8")
    require(fn["body"] == "Opaque" and fn["signature"]["inputs"] == [{"Untagged": {"Scalar": "Char"}}] and
            fn["signature"]["output"] == {"Untagged": {"Scalar": USIZE}}, "character signature")
    old = fn["def_id"]
    idx = len(c["fun_decls"])
    decl = deepcopy(fn)
    decl["def_id"] = idx
    decl["item_meta"]["name"][-1]["Ident"][0] = "codepoint"
    for key in ("item_names", "short_names"):
        for d in list(c[key]):
            if d["key"] == {"Fun": old}:
                entry = deepcopy(d)
                entry["key"] = {"Fun": idx}
                entry["value"][-1]["Ident"][0] = "codepoint"
                c[key].append(entry)
    c["fun_decls"].append(decl)
    order = c["ordered_decls"]
    order.insert(order.index({"Fun": {"NonRec": old}}), {"Fun": {"NonRec": idx}})
    return idx


USIZE = {"Integer": {"Unsigned": "Usize"}}


def code(k):
    value = {"Integer": {"Unsigned": ["Usize", str(k)]}}
    return {"Const": {"Untagged": {"kind": value, "ty": {"Untagged": {"Scalar": USIZE}}}}}


def characters(c, f, fresh):
    cast = cast_function(c)
    slots = f["body"]["Structured"]["locals"]["locals"]

    def temp(ty):
        n = len(slots)
        slot = dict(slots[47], index=n, ty=ty)
        slots.append(slot)
        return {"kind": {"Local": n}, "ty": ty}

    def emit(stmt, k):
        return dict(stmt, id=next(fresh), kind=k)

    def convert(dest, arg, stmt):
        require(dest["ty"] == {"Untagged": {"Scalar": USIZE}} and
                (arg["Move"] if "Move" in arg else arg["Copy"][0])["ty"] == {"Untagged": {"Scalar": "Char"}},
                "Unicode scalar conversion")
        func = {"Regular": {"kind": {"Fun": cast},
                           "generics": {"regions": [], "types": [], "const_generics": [], "trait_refs": []}}}
        unwind = dict(f["body"]["Structured"]["body"], id=next(fresh),
                      statements=[emit(stmt, "UndefinedBehavior")])
        return {"Call": {"call": {"func": func, "args": [arg], "safety": "Inherit"},
                         "dest": dest, "on_unwind": unwind}}

    _, (seq, index, table), (_, _, guard) = list(switch_sites(f["body"]))
    test = guard["data"]
    require(test["fallback"] == 0 and test["branches"] == [[scalar("Bool", {"Bool": False}), 1]],
            "boolean condition")
    stmt = seq[index]
    choice = table["data"]
    source = choice["scrutinee"]["Value"]
    require("Copy" in source and sorted([i for _, i in choice["branches"]] + [choice["fallback"]])
            == list(range(len(table["branches"]))), "character switch")
    point = temp({"Untagged": {"Scalar": USIZE}})
    rest = table["branches"][choice["fallback"]]
    for label, i in reversed(choice["branches"]):
        char = label["Untagged"]["kind"]["Char"]
        require(label == scalar("Char", {"Char": char}), "character constant")
        flag = temp({"Untagged": {"Scalar": "Bool"}})
        n = local(flag)
        cases = [dict(b, statements=[emit(stmt, {"StorageDead": n})] + sequence(b))
                 for b in (table["branches"][i], rest)]
        data = dict(test, scrutinee={"Value": {"Move": flag}})
        compare = {"BinaryOp": ["Eq", {"Move": point}, code(ord(char))]}
        steps = [emit(stmt, {"StorageLive": local(point)}), emit(stmt, convert(point, source, stmt)),
                 emit(stmt, {"StorageLive": n}), emit(stmt, {"Assign": [flag, compare]}),
                 emit(stmt, {"StorageDead": local(point)}),
                 emit(stmt, {"Switch": {"data": data, "branches": cases}})]
        rest = dict(rest, statements=steps, id=next(fresh))
    seq[index:index + 1] = steps

    matches = []
    for b in list(nodes(f["body"])):
        for j, st in enumerate(b.get("statements", [])):
            if not isinstance(st["kind"], dict) or "Assign" not in st["kind"]:
                continue
            dest, expr = st["kind"]["Assign"]
            if "UnaryOp" in expr:
                op, arg = expr["UnaryOp"]
                require(op == {"Cast": {"Scalar": USIZE}}, "character to usize")
                st["kind"] = convert(dest, arg, st)
            if expr.get("BinaryOp", [None])[0] == "Le":
                matches.append((sequence(b), j, expr["BinaryOp"]))
    (seq, index, op), = matches
    stmt = seq[index]
    tmp = temp({"Untagged": {"Scalar": USIZE}})
    limit = op[2]["Const"]["Untagged"]["kind"]["Char"]
    conversion = convert(tmp, op[1], stmt)
    op[1:] = [{"Move": tmp}, code(ord(limit))]
    seq[index:index + 1] = [emit(stmt, {"StorageLive": local(tmp)}), emit(stmt, conversion),
                            stmt, emit(stmt, {"StorageDead": local(tmp)})]


def arrays(c, f, fresh):
    slots = f["body"]["Structured"]["locals"]["locals"]
    hex_table = declared(c, "global_decls", "json_wire::quoted::HEX")
    ref, args = hex_table["value"]["Untagged"]["kind"]["Call"]
    init = statements(c["fun_decls"][ref["kind"]["Fun"]])
    require(not args and len(init) == 5 and init[-1]["kind"] == "Return" and
            all("StorageLive" in a["kind"] for a in init[:2]), "JSON hex initializer")
    table, values = init[2]["kind"]["Assign"]
    result, shared = init[3]["kind"]["Assign"]
    require(local(result) == 0 and shared["Ref"]["kind"] == "Shared" and
            shared["Ref"]["place"] == table and "Array" in values["Aggregate"][0] and
            len(values["Aggregate"][1]) == 16 and all("Const" in x for x in values["Aggregate"][1]),
            "JSON hex table")
    reads = repeats = 0
    for block in list(nodes(f["body"])):
        seq = block.get("statements", [])
        for j in reversed(range(len(seq))):
            st = seq[j]
            if not isinstance(st["kind"], dict) or "Assign" not in st["kind"]:
                continue
            dest, expr = st["kind"]["Assign"]
            if "Use" not in expr:
                continue
            operand, _ = expr["Use"]
            const = operand.get("Const", {}).get("Untagged", {})
            repeat = const.get("kind", {}).get("Repeat")
            if repeat:
                require(repeat["count"] == code(2)["Const"] and
                        repeat["value"]["Untagged"]["kind"] == {"Integer": {"Unsigned": ["U8", "92"]}},
                        "JSON repeated slash")
                st["kind"]["Assign"][1] = {"Aggregate": [const["ty"]["Untagged"],
                                                          [{"Const": repeat["value"]}] * 2]}
                repeats += 1
            if operand.get("Read", {}).get("kind", {}).get("Global", {}).get("id") != hex_table["def_id"]:
                continue
            n = len(slots)
            slots.append(dict(slots[114], index=n, ty=table["ty"]))
            target = dict(table, kind={"Local": n})
            ref = deepcopy(shared)
            ref["Ref"]["place"] = target
            seq[j:j + 1] = [dict(st, id=next(fresh), kind={"StorageLive": n}),
                            dict(st, id=next(fresh), kind={"Assign": [target, values]}),
                            dict(st, kind={"Assign": [dest, ref]})]
            reads += 1
    require((reads, repeats) == (2, 1), "JSON constant uses")


source, dest = map(Path, sys.argv[1:])
data = json.loads(source.read_bytes())
crate = data["translated"]
ids = fresh_ids(crate)
finish = runpy.run_path(str(Path(syntax_llbc.__file__).with_name("prepare-parser-llbc.py")))["finish_branches"]
finish(declared(crate, "fun_decls", "json_interchange::encode"))
loop_exits(crate, declared(crate, "fun_decls", "json_interchange::write_value"), ids)
quoted = declared(crate, "fun_decls", "json_wire::quoted")
arrays(crate, quoted, ids)
characters(crate, quoted, ids)
dest.write_text(json.dumps(data))
