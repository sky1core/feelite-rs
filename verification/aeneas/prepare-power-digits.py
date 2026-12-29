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


def place(i, table):
    return {"kind": {"Local": i}, "ty": table[i]["ty"]}


def new_block(span, items):
    return {"span": span, "id": next(ids), "statements": items}


def statement(span, kind):
    return {"span": span, "id": next(ids), "kind": kind, "comments_before": []}


def unique_call(name):
    call, = (n["Call"] for n in walk(body) if "Call" in n and callee(n["Call"]) == ident(name))
    return call


def callee(call):
    fn = call["call"]["func"]["Regular"]["kind"]["Fun"]
    return functions[fn]["item_meta"]["name"][-1]


def local_ids(nodes):
    return {v["Local"] for v in walk(nodes) if "Local" in v}


def dead(i):
    return {"StorageDead": i}


def live(i):
    return {"StorageLive": i}


def helper_decl():
    inputs = deepcopy([local["ty"] for local in locals_[1:3]])
    regions = []
    for i, ty in enumerate(inputs):
        region, = (node for node in walk(ty) if "Body" in node)
        regions.append(dict(region))
        del region["Body"]
        region["Var"] = {"Free": i}
    unit = {"Aggregate": [{"Adt": [result["Untagged"]["Adt"], None, None]}, []]}
    steps = [statement(span, live(0)), *chunk,
             statement(span, {"Assign": [place(0, locals_), unit]}), statement(span, "Return")]
    number = len(functions)
    helper = deepcopy(constructor)
    name = module + [ident("write_bytes")]
    helper["item_meta"].update(name=name, span=span, source_text=None)
    helper["def_id"] = number
    lifetime, = helper["generics"]["regions"]
    helper["generics"]["regions"].append(dict(lifetime, index=1, name="'b"))
    helper["signature"].update(inputs=inputs, output=result)
    helper["body"] = {"Structured": dict(
        span=span, bound_body_regions=body["bound_body_regions"],
        locals=dict(arg_count=2, locals=locals_), body=new_block(span, steps), comments=[])}
    functions.append(helper)
    crate["item_names"].append({"key": {"Fun": number}, "value": name})
    crate["short_names"].append({"key": {"Fun": number}, "value": name[-1:]})
    order = crate["ordered_decls"]
    position = order.index({"Fun": {"NonRec": constructor["def_id"]}})
    order.insert(position, {"Fun": {"NonRec": number}})
    generics = dict(regions=regions, types=[], const_generics=[], trait_refs=[])
    return {"Regular": {"kind": {"Fun": number}, "generics": generics}}


source, dest = map(Path, sys.argv[1:])
data = json.loads(source.read_bytes())
crate = data["translated"]
functions = crate["fun_decls"]
module = [ident("feelite_decnum"), ident("rounded_power")]
constructor, = (f for f in functions if f and f["item_meta"]["name"][:-2] == module
                and f["item_meta"]["name"][-1] == ident("from_nonzero_words"))
body = constructor["body"]["Structured"]
seq = body["body"]["statements"]
table = body["locals"]["locals"]
ids = itertools.count(1 + max(n["id"] for n in walk(functions)
                              if "span" in n and isinstance(n.get("id"), int)))
first, = (i for i, s in enumerate(seq) if "Call" in s["kind"]
          and callee(s["kind"]["Call"]) == ident("iter"))
loop, = (i for i, s in enumerate(seq) if "Loop" in s["kind"])
span = seq[loop]["span"]
left = unique_call("iter_mut")["dest"]["kind"]["Local"]
right = unique_call("iter")["call"]["args"][0]["Move"]["kind"]["Local"]
args = [left, right]
if unique_call("zip")["call"]["args"][0] != {"Move": place(left, table)} or \
        table[right]["ty"]["Untagged"]["Ref"][2] != "Shared":
    raise ValueError("Expected a mutable destination iterator and a shared source slice")
calls = [v["Call"] for v in walk(seq[first:loop + 1]) if "Call" in v]
if [callee(c) for c in calls] != [ident(n) for n in ("iter", "rev", "zip", "into_iter", "next")]:
    raise ValueError("Unexpected digit-loop call sequence")
endings = [[s["kind"] for s in c["on_unwind"]["statements"]] for c in calls]
if not all(t == endings[0] for t in endings) or endings[0][-1] != "UnwindResume" or \
        not all(set(v) == {"StorageDead"} for v in endings[0][:-1]):
    raise ValueError("Unexpected unwind path in digit loop")
exits = [n["kind"] for n in walk(seq[loop]) if "span" in n and "kind" in n
         and ("Break" in n["kind"] or "Continue" in n["kind"] or n["kind"] == "Return")]
if exits != [{"Break": 0}, {"Continue": 0}]:
    raise ValueError("Expected a local break and continue")
temps = local_ids(seq[first:loop + 1]) - set(args)
if len(temps) != 12 or {table[i]["name"] for i in temps} != {None, "iter", "digit", "byte"}:
    raise ValueError("Unexpected digit-loop locals")
if local_ids(seq[:first]) & temps or local_ids(seq[loop + 1:]) & (temps | set(args)):
    raise ValueError("Digit-loop locals have external uses")
starts = [live(i) for i in temps]
ends = [dead(i) for i in temps]
before, after = seq[:first], seq[loop + 1:]
if any(s["kind"] in ends for s in before) or any(s["kind"] in starts for s in after):
    raise ValueError("Unexpected lifetimes of digit-loop locals")
chunk = [s for s in before if s["kind"] in starts] + seq[first:loop + 1] + [
    s for s in after if s["kind"] in ends]
for arg in args:
    if sum(s["kind"] == dead(arg) for s in chunk) != 1:
        raise ValueError("Expected the input iterator and slice to expire within the loop block")
unwind = new_block(span, [statement(span, dead(k["StorageDead"])) for k in endings[0][:-1]
                          if k["StorageDead"] not in temps] + [statement(span, "UnwindResume")])
for call in calls:
    expired = [statement(span, dead(k["StorageDead"])) for k in endings[0][:-1] if k in ends]
    call["on_unwind"] = new_block(span, expired + [statement(span, "UnwindResume")])
result = {"Untagged": {"Adt": {"id": 0, "generics": dict(
    regions=[], types=[], const_generics=[], trait_refs=[]), "builtin": "Tuple"}}}
remap = {k: i for i, k in enumerate([*args, *sorted(temps)], 1)}
locals_ = [dict(deepcopy(table[0]), ty=result)]
for index in remap:
    local = table[index]
    if local["borrowck_constraints"] or local["drop_flag_for"] is not None:
        raise ValueError("Unexpected constraints on a digit loop local")
    locals_.append(dict(deepcopy(local), index=remap[index]))
target = len(table)
table.append(dict(deepcopy(locals_[0]), index=target))
prefix = [s for s in before if s["kind"] not in starts]
suffix = [s for s in after if s["kind"] not in ends]
for node in walk([prefix, suffix]):
    if "statements" in node:
        node["statements"][:] = [s for s in node["statements"] if s["kind"] not in ends]
for node in walk(chunk):
    for key in ("Local", "StorageDead", "StorageLive"):
        if key in node:
            node[key] = remap[node[key]]
arguments = [{"Move": place(i, table)} for i in args]
call = dict(func=helper_decl(), args=arguments, safety="Inherit")
invocation = dict(call=call, dest=place(target, table), on_unwind=unwind)
seq[:] = prefix + [statement(span, live(target)), statement(span, {"Call": invocation}),
                   statement(span, dead(target)), statement(span, dead(right)),
                   statement(span, dead(left))] + suffix
dest.write_text(json.dumps(data))
