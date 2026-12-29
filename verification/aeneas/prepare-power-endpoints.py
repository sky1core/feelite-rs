# SPDX-License-Identifier: Apache-2.0
from copy import deepcopy
from pathlib import Path
import itertools
import json
import sys


def walk(x):
    if isinstance(x, dict):
        yield x
        for v in x.values():
            yield from walk(v)
    elif isinstance(x, list):
        for v in x:
            yield from walk(v)


def ident(name):
    return {"Ident": [name, 0]}


def method(name):
    function, = (f for f in functions if f and f["item_meta"]["name"][-1] == ident(name))
    path = function["item_meta"]["name"]
    receiver = path[-2]["Impl"]["Ty"]["skip_binder"]["Untagged"]["Adt"]
    if path[:-2] != module or receiver["id"] != bound:
        raise ValueError(f"Expected a Bound method for {name}")
    _, ty, kind = function["signature"]["inputs"][0]["Untagged"]["Ref"]
    if kind != "Shared" or ty["Untagged"]["Adt"]["id"] != bound:
        raise ValueError(f"Expected a shared receiver for {name}")
    return function


def read_view(name):
    body = method(name)["body"]["Structured"]
    projections = []
    for node in walk(body):
        read = node.get("Ref")
        if not isinstance(read, dict) or read.get("kind") != "Shared":
            continue
        place = read["place"]["kind"].get("Projection")
        if not place or place[1] != "Deref":
            continue
        field = place[0]["kind"].get("Projection")
        if not field or field[1] != {"Field": [None, 0]}:
            continue
        base, op = field[0]["kind"]["Projection"]
        if op != "Deref" or base["kind"] != {"Local": 1}:
            raise ValueError("Expected the digits of the shared receiver")
        ptr, op = read["ptr_metadata"]["Read"]["kind"]["Projection"]
        if op != "PtrMetadata" or ptr != place[0]:
            raise ValueError("Expected the length of the same digits")
        projections.extend([place[0], ptr])
    mutable = [v["Ref"] for v in walk(body) if is_digit_ref(v)]
    if len(projections) != (0 if name == "overflow" else 2) or \
            {id(item["ty"]["Untagged"]["Ref"]) for item in projections} != set(map(id, mutable)):
        raise ValueError(f"Unexpected digit access in {name}")
    for ref in mutable:
        ref[2] = "Shared"


def is_digit_ref(node):
    ref = node.get("Ref")
    return isinstance(ref, list) and ref[1] == digits and ref[2] == "Mut"


def uses_bound(function):
    return any(isinstance(n.get("Adt"), dict) and n["Adt"]["id"] == bound
               for part in ("signature", "body") for n in walk(function[part]))


def place(i, table):
    return {"kind": {"Local": i}, "ty": table[i]["ty"]}


def new_block(span, items):
    return {"span": span, "id": next(ids), "statements": items}


def statement(span, kind):
    return {"span": span, "id": next(ids), "kind": kind, "comments_before": []}


def isolate(seq, j, index):
    loop = seq[j]
    span = loop["span"]
    target = seq[j - 1]["kind"]["Assign"][0]
    it = target["kind"]["Local"]
    table = body["locals"]["locals"]
    coeff, = (loc["index"] for loc in table if loc["name"] == "coeff")
    if table[it]["name"] != "iter" or table[coeff]["ty"] != append["signature"]["output"]:
        raise ValueError("Expected a digit iterator and a Uint256 accumulator")
    calls = [m["Call"] for m in walk(loop) if "Call" in m]
    step, emit = calls
    iterator = functions[step["call"]["func"]["Regular"]["kind"]["Fun"]]
    if iterator["item_meta"]["name"][-1] != ident("next") or \
            emit["call"]["func"]["Regular"]["kind"] != {"Fun": append["def_id"]}:
        raise ValueError("Expected iterator next and append_bounded")
    cleanups = [[s["kind"] for s in call["on_unwind"]["statements"]] for call in calls]
    if cleanups[0] != cleanups[1] or cleanups[0][-1] != "UnwindResume" or \
            not all(set(v) == {"StorageDead"} for v in cleanups[0][:-1]):
        raise ValueError("Unexpected unwind path in digit loop")
    unwind = step["on_unwind"]
    for call in calls:
        call["on_unwind"] = new_block(span, [statement(span, "UnwindResume")])
    endings = [m["kind"] for m in walk(loop) if "span" in m and "kind" in m
               and ("Break" in m["kind"] or "Continue" in m["kind"] or m["kind"] == "Return")]
    if endings != [{"Break": 0}, {"Continue": 0}]:
        raise ValueError("Expected one local break and one local continue")
    temps = sorted(m["StorageLive"] for m in walk(loop) if "StorageLive" in m)
    tail = seq[j + 1:j + 3]
    if temps != list(range(it + 1, it + 8)) or [s["kind"] for s in tail] != [
            {"StorageDead": it + 3}, {"StorageDead": it + 1}] or \
            seq[j + 3]["kind"] != {"StorageDead": it}:
        raise ValueError("Unexpected lifetime of a digit loop temporary")
    indices = [it, coeff, *temps]
    if any(m.get("Local") in indices and m["Local"] != coeff
           for m in walk(seq[j + 3:])):
        raise ValueError("Unexpected use of a digit loop temporary after the loop")
    remap = {old: new for new, old in enumerate(indices, 1)}
    locals_ = [dict(deepcopy(table[coeff]), index=0, name=None)]
    for old in indices:
        var = table[old]
        if var["borrowck_constraints"] or var["drop_flag_for"] is not None:
            raise ValueError("Unexpected constraints on a digit loop local")
        locals_.append(dict(deepcopy(var), index=remap[old]))
    for node in walk([loop, tail]):
        for field in ("Local", "StorageDead", "StorageLive"):
            if field in node:
                node[field] = remap[node[field]]
    arg = deepcopy(locals_[1]["ty"])
    ref, = (v for v in walk(arg) if "Body" in v)
    region = dict(ref)
    del ref["Body"]
    ref["Var"] = {"Free": 0}
    result = {"Use": [{"Move": place(2, locals_)}, "Yes"]}
    statements = [statement(span, {"StorageLive": 0}), loop, *tail,
                  statement(span, {"Assign": [place(0, locals_), result]}),
                  statement(span, {"StorageDead": 2}), statement(span, {"StorageDead": 1}),
                  statement(span, "Return")]
    number = len(functions)
    helper = deepcopy(append)
    name = module + [ident(f"quantize_loop{index}")]
    helper["def_id"] = number
    helper["item_meta"].update(name=name, span=span, source_text=None)
    helper["generics"]["regions"] = [quantize["generics"]["regions"][0]]
    helper["signature"]["inputs"] = [arg, table[coeff]["ty"]]
    helper["body"] = {"Structured": dict(
        span=span, bound_body_regions=body["bound_body_regions"],
        locals=dict(arg_count=2, locals=locals_), body=new_block(span, statements), comments=[])}
    functions.append(helper)
    crate["item_names"].append({"key": {"Fun": number}, "value": name})
    crate["short_names"].append({"key": {"Fun": number}, "value": name[-1:]})
    order = crate["ordered_decls"]
    before = order.index({"Fun": {"NonRec": quantize["def_id"]}})
    order.insert(before, {"Fun": {"NonRec": number}})
    generics = dict(regions=[region], types=[], const_generics=[], trait_refs=[])
    func = {"Regular": {"kind": {"Fun": number}, "generics": generics}}
    args = [{"Move": place(i, table)} for i in (it, coeff)]
    call = dict(func=func, args=args, safety="Inherit")
    invocation = dict(call=call, dest=place(coeff, table), on_unwind=unwind)
    seq[j:j + 3] = [statement(span, {"Call": invocation})]


source, dest = map(Path, sys.argv[1:])
data = json.loads(source.read_bytes())
crate = data["translated"]
functions = crate["fun_decls"]
module = [ident("feelite_decnum"), ident("rounded_power")]
bound, = (i for i, t in enumerate(crate["type_decls"]) if t and
          t["item_meta"]["name"] == module + [ident("Bound")])
append, = (f for f in functions if f and f["item_meta"]["name"] == module + [ident("append_bounded")])
field = crate["type_decls"][bound]["kind"]["Struct"][0]
byte = {"Untagged": {"Scalar": {"Integer": {"Unsigned": "U8"}}}}
digits = {"Untagged": {"Slice": [byte, None]}}
if field["name"] != "digits" or not is_digit_ref(field["ty"]["Untagged"]):
    raise ValueError("Expected Bound.digits as a mutable byte slice")
methods = ("prefix", "overflow", "quantize")
convert, = (f for f in functions if f and
            f["item_meta"]["name"] == module + [ident("convert_bracket")])
receivers = convert["signature"]["inputs"][:2]
if len(receivers) != 2 or any(ty["Untagged"]["Ref"][2] != "Shared" or
                             ty["Untagged"]["Ref"][1]["Untagged"]["Adt"]["id"] != bound
                             for ty in receivers):
    raise ValueError("Expected two shared bounds")
users = {f["def_id"] for f in functions if f and uses_bound(f)}
if users != {convert["def_id"], *(method(n)["def_id"] for n in methods)} or any(
        is_digit_ref(n) for n in walk(convert["body"])):
    raise ValueError("Unexpected use of Bound")
for name in methods:
    read_view(name)
field["ty"]["Untagged"]["Ref"][2] = "Shared"
quantize = method("quantize")
body = quantize["body"]["Structured"]
ids = itertools.count(1 + max(n["id"] for n in walk(functions)
                              if "span" in n and isinstance(n.get("id"), int)))
loops = [(m["statements"], j) for m in walk(body) if "statements" in m
         for j, stmt in enumerate(m["statements"]) if "Loop" in stmt["kind"]]
if len(loops) != 2:
    raise ValueError("Expected two digit loops")
for index, (seq, j) in enumerate(loops):
    isolate(seq, j, index)
dest.write_text(json.dumps(data))
