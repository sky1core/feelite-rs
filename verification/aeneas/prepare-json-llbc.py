# SPDX-License-Identifier: Apache-2.0
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import runpy
import sys

import syntax_llbc
from syntax_llbc import (
    declared, fresh_ids, local, name, nodes, require, scalar, sequence, statements,
)


def switch_sites(body):
    for b in nodes(body):
        for i, stmt in enumerate(b.get("statements", [])):
            k = stmt["kind"]
            if isinstance(k, dict) and "Switch" in k:
                yield sequence(b), i, k["Switch"]


def tail_loops(f):
    def walk(seq, tail=()):
        for i, stmt in enumerate(seq):
            k = stmt["kind"]
            if not isinstance(k, dict):
                continue
            if "Switch" in k:
                for branch in k["Switch"]["branches"]:
                    walk(sequence(branch), (*seq[i + 1:], *tail))
            if "Loop" not in k:
                continue
            suffix = [st["kind"] for st in (*seq[i + 1:], *tail)]
            require(suffix[-1:] == ["Return"] and
                    all(isinstance(st, dict) and "StorageDead" in st for st in suffix[:-1]),
                    "JSON tail loop continuation")
            blocks = [sequence(block) for block in nodes(k["Loop"]) if block.get("statements")]
            require(not any(isinstance(st["kind"], dict) and "Loop" in st["kind"]
                            for block in blocks for st in block), "JSON unnested loop")
            for block in blocks:
                if block[-1]["kind"] not in ("Return", {"Break": 0}):
                    continue
                require(any(step.get("dest", {}).get("kind") == {"Local": 0}
                            or "Assign" in step and step["Assign"][0]["kind"] == {"Local": 0}
                            for step in nodes([st["kind"] for st in block])), "JSON loop result")
                if block[-1]["kind"] == "Return":
                    block[:] = [st for st in block if st["kind"] not in suffix[:-1]]
                    block[-1]["kind"] = {"Break": 0}

    walk(statements(f))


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
        slot = dict(slots[0], index=n, ty=ty)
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

    sites = list(switch_sites(f["body"]))
    (seq, index, table), = (site for site in sites if site[2]["data"]["branches"] and
                            all("Char" in tag["Untagged"]["kind"] for tag, _ in
                                site[2]["data"]["branches"]))
    (guard,), = ([st["kind"]["Switch"]] for st in sequence(
        table["branches"][table["data"]["fallback"]])
        if isinstance(st["kind"], dict) and "Switch" in st["kind"])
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
            slots.append(dict(slots[0], index=n, ty=table["ty"]))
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
encode = declared(crate, "fun_decls", "json_interchange::encode")
write = declared(crate, "fun_decls", "json_interchange::write_value")
quoted = declared(crate, "fun_decls", "json_wire::quoted")
for fn, digest in (
    (encode, "6d760e2b0200d4046b7890b49507c28cf0e71b56d4ff0a85cb3c49cb9afae355"),
    (write, "d346f75868240fcb4343c279c816aa6362da3b3ebccbf0707e8a94ab86b636b6"),
    (quoted, "c49ed54c615a3d9220d808c28c9afa3d0a7e8ded787e09a1136f631ea7f70629"),
):
    require(hashlib.sha256(fn["item_meta"]["source_text"].encode()).hexdigest() == digest,
            name(fn) + " source")
finish(encode)
for fn in (write, quoted):
    tail_loops(fn)
    finish(fn)
arrays(crate, quoted, ids)
characters(crate, quoted, ids)
dest.write_text(json.dumps(data))
