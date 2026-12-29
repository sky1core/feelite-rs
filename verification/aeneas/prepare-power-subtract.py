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


def ids(x):
    return {n["Local"] for n in walk(x) if "Local" in n}


def place(i):
    return {"kind": {"Local": i}, "ty": table[i]["ty"]}


def make(kind):
    return dict(span=span, id=next(uid), kind=kind, comments_before=[])


def project(steps, function):
    body = function["body"]["Structured"]
    original = body["locals"]["locals"]
    indices = [0, 1, 2, *sorted(ids(steps) - {0, 1, 2})]
    index = {old: i for i, old in enumerate(indices)}
    if any(original[i]["borrowck_constraints"] or original[i]["drop_flag_for"] is not None
           for i in index):
        raise ValueError("Unexpected constraints on subtraction locals")
    body["locals"]["locals"] = [dict(original[k], index=i) for i, k in enumerate(indices)]
    body["body"]["statements"] = steps
    excluded = [{k: i} for i in range(len(original)) if i not in index
                for k in ("StorageLive", "StorageDead")]
    for node in walk(body["body"]):
        if "statements" in node:
            node["statements"][:] = [s for s in node["statements"] if s["kind"] not in excluded]
        for k in ("Local", "StorageLive", "StorageDead"):
            if k in node:
                node[k] = index[node[k]]


def call_name(c):
    target = c["call"]["func"]["Regular"]["kind"]["Fun"]
    return functions[target]["item_meta"]["name"][-1]["Ident"][0]


source, dest = map(Path, sys.argv[1:])
data = json.loads(source.read_bytes())
crate = data["translated"]
functions = crate["fun_decls"]
module = [{"Ident": [n, 0]} for n in ("feelite_decnum", "rounded_power")]
callee, = (f for f in functions if f and f["item_meta"]["name"] ==
           module + [{"Ident": ["subtract_residue", 0]}])
body = callee["body"]["Structured"]
seq = body["body"]["statements"]
table = body["locals"]["locals"]
uid = itertools.count(1 + max(n["id"] for n in walk(functions)
                              if "span" in n and isinstance(n.get("id"), int)))
calls = [v["Call"] for v in walk(seq) if "Call" in v]
if [call_name(c) for c in calls] != [
        "residue_order", "is_lt", "iter_mut", "zip", "into_iter", "next", "from",
        "len", "index", "index_mut"]:
    raise ValueError("Unexpected subtraction calls")
loop, = (i for i, s in enumerate(seq) if "Loop" in s["kind"])
span = seq[loop]["span"]
exits = [n["kind"] for n in walk(seq[loop]) if "span" in n and "kind" in n
         and ("Break" in n["kind"] or "Continue" in n["kind"] or n["kind"] == "Return")]
if exits != [{"Break": 0}, {"Continue": 0}]:
    raise ValueError("Expected a local break and continue")
borrow, = (local["index"] for local in table if local["name"] == "borrow")
result = table[borrow]["ty"]
if result != {"Untagged": {"Scalar": {"Integer": {"Signed": "I8"}}}}:
    raise ValueError("Expected a signed byte for the final borrow")
start, = (i for i, s in enumerate(seq) if s["kind"] == {"StorageLive": borrow})
end = loop + 1
while "StorageDead" in seq[end]["kind"]:
    end += 1
init = next(i for i, s in enumerate(seq) if "StorageLive" not in s["kind"])
done, = (i for i, s in enumerate(seq) if "Assign" in s["kind"] and
         s["kind"]["Assign"][0]["kind"] == {"Local": 0})
if not init < start < loop < end < done or seq[-1]["kind"] != "Return" or \
        any("StorageDead" not in s["kind"] for s in seq[done + 1:-1]) or \
        ids(seq[start:end]) & ids(seq[:start] + seq[end:]) != {1, 2, borrow}:
    raise ValueError("Unexpected lifetime of a subtraction local")
if "FakeRead" not in seq[start + 2]["kind"]["Borrowck"] or ids(seq[start + 2]) != {borrow}:
    raise ValueError("Expected the borrow initializer")
left, right = [c["call"]["args"][-1]["Move"]["kind"]["Local"] for c in calls[2:4]]
arguments = []
release = []
for i, k in enumerate((left, right), 1):
    pos, = (j for j, s in enumerate(seq) if s["kind"] == {"StorageLive": k})
    if not start < pos < loop or seq[pos + 2]["kind"]["Call"] != calls[i + 1] or \
            seq[pos + 3]["kind"] != {"StorageDead": k}:
        raise ValueError("Expected slice reborrows for the mutable zip")
    lhs, rhs = seq[pos + 1]["kind"]["Assign"]
    if lhs != place(k) or ids(rhs) != {i} or table[k]["ty"]["Untagged"]["Ref"][1:] != \
            table[i]["ty"]["Untagged"]["Ref"][1:]:
        raise ValueError("Inconsistent zip source")
    if i == 1:
        ref = rhs["Ref"]
        if ref["kind"] != "TwoPhaseMut" or ref["place"]["kind"]["Projection"] != [place(i), "Deref"] or \
                ref["ptr_metadata"]["Read"]["kind"]["Projection"] != [place(i), "PtrMetadata"]:
            raise ValueError("Expected the mutable value and its own length")
    elif rhs["Use"][0]["Copy"][0] != place(i):
        raise ValueError("Expected a shared copy of the denominator")
    arguments.extend(seq[pos:pos + 2])
    release.insert(0, seq[pos + 3])
endings = [[s["kind"] for s in c["on_unwind"]["statements"]] for c in calls[2:7]]
if not all(t == endings[0] for t in endings) or endings[0][-1] != "UnwindResume" or \
        not all(set(e) == {"StorageDead"} for e in endings[0][:-1]):
    raise ValueError("Unexpected cleanup on subtraction failure")
helper = deepcopy(callee)
number = len(functions)
name = module + [{"Ident": ["subtract_digits", 0]}]
helper["def_id"] = number
helper["item_meta"].update(name=name, span=span, source_text=None)
helper["signature"]["output"] = result
inner = helper["body"]["Structured"]
inner["locals"]["locals"][0]["ty"] = result
steps = inner["body"]["statements"]
ret = make({"Assign": [dict(place(0), ty=result), {"Use": [{"Move": place(borrow)}, "Yes"]}]})
project(steps[:init] + steps[start:end] + [ret] + steps[done + 1:], helper)
functions.append(helper)
crate["item_names"].append({"key": {"Fun": number}, "value": name})
crate["short_names"].append({"key": {"Fun": number}, "value": name[-1:]})
order = crate["ordered_decls"]
index = order.index({"Fun": {"NonRec": callee["def_id"]}})
order.insert(index, {"Fun": {"NonRec": number}})
regions = [table[k]["ty"]["Untagged"]["Ref"][0] for k in (left, right)]
generics = dict(regions=regions, types=[], const_generics=[], trait_refs=[])
fn = {"Regular": dict(kind={"Fun": number}, generics=generics)}
call = dict(func=fn, args=[{"Move": place(i)} for i in (left, right)], safety="Inherit")
step = make({"Call": dict(call=call, dest=place(borrow), on_unwind=calls[2]["on_unwind"])})
project(seq[:start + 1] + arguments + [step] + release + [seq[start + 2]] + seq[end:], callee)
dest.write_text(json.dumps(data))
