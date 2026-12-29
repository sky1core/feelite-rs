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
    if len(projections) != 2 or \
            {id(item["ty"]["Untagged"]["Ref"]) for item in projections} != set(map(id, mutable)):
        raise ValueError(f"Unexpected digit access in {name}")
    for ref in mutable:
        ref[2] = "Shared"


def is_digit_ref(node):
    ref = node.get("Ref")
    return isinstance(ref, list) and ref[1] == digits and ref[2] == "Mut"


def function(name):
    item, = (f for f in functions if f and f["item_meta"]["name"] == module + [ident(name)])
    return item


def uses_bound(f):
    return any(isinstance(n.get("Adt"), dict) and n["Adt"]["id"] == bound
               for part in ("signature", "body") for n in walk(f[part]))


def call_name(c):
    target = c["call"]["func"]["Regular"]["kind"]["Fun"]
    return functions[target]["item_meta"]["name"][-1]["Ident"][0]


def ids(x):
    return {n["Local"] for n in walk(x) if "Local" in n}


def place(i):
    return {"kind": {"Local": i}, "ty": table[i]["ty"]}


def renumber(steps, index):
    for node in walk(steps):
        for key in ("Local", "StorageLive", "StorageDead"):
            if key in node:
                node[key] = index[node[key]]


def argument(i, make, before, after):
    name = table[i]["name"]
    if name == "digits":
        use, = (n["Use"] for n in walk(steps) if "Use" in n and ids(n["Use"]) == {i})
        if use[0]["Copy"][0] != place(i) or use[1] != "Yes":
            raise ValueError("Expected a copy of the digit count")
        return deepcopy(use[0])
    if name not in ("denominator", "remainder"):
        return {"Move": place(i)}
    mutable = name == "remainder"
    template = "fill" if mutable else "residue_order"
    call, = (n["Call"] for n in walk(steps) if "Call" in n and call_name(n["Call"]) == template)
    old = call["call"]["args"][0 if mutable else 1]["Move"]
    ref, = (lhs_rhs[1]["Ref"] for n in walk(steps) if (lhs_rhs := n.get("Assign")) and lhs_rhs[0] == old)
    region, target, mode = old["ty"]["Untagged"]["Ref"]
    if target != digits or "Body" not in region or mode != ("Mut" if mutable else "Shared") or \
            ref["kind"] != ("TwoPhaseMut" if mutable else "Shared") or \
            ref["place"]["kind"] != {"Projection": [place(i), "Deref"]} or \
            ref["ptr_metadata"]["Read"]["kind"] != {"Projection": [place(i), "PtrMetadata"]}:
        raise ValueError(f"Expected a reborrow of the same slice for {name}")
    local = deepcopy(table[old["kind"]["Local"]])
    fresh = len(table)
    local["index"] = fresh
    local["ty"]["Untagged"]["Ref"][0] = {"Body": body["bound_body_regions"]}
    body["bound_body_regions"] += 1
    table.append(local)
    before.extend([make({"StorageLive": fresh}),
                   make({"Assign": [place(fresh), {"Ref": deepcopy(ref)}]})])
    after.insert(0, make({"StorageDead": fresh}))
    return {"Move": place(fresh)}


def outline(seq, loop, label, names, result, expected):
    position = seq.index(loop)
    seq.pop(position)
    span = loop["span"]
    calls = [n["Call"] for n in walk(loop) if "Call" in n]
    if [call_name(c) for c in calls] != expected:
        raise ValueError(f"Unexpected calls in {label}")
    exits = [n["kind"] for n in walk(loop) if "span" in n and "kind" in n
             and ("Break" in n["kind"] or "Continue" in n["kind"] or n["kind"] == "Return")]
    count = 2 if label == "divide_digits" else 1
    if exits != [{"Break": 0}] * count + [{"Continue": 0}] * count:
        raise ValueError(f"Unexpected exits in {label}")
    captured = ids(loop) & ids(steps)
    if sorted(table[i]["name"] for i in captured) != sorted(names):
        raise ValueError(f"Unexpected live variables in {label}")
    params = {table[i]["name"]: i for i in captured}
    inputs = [params[n] for n in names]
    value = params[result]
    output = table[value]["ty"]
    if any("Body" in n for n in walk(output)):
        raise ValueError("Expected an owned loop result")
    temps = sorted(ids(loop) - captured)
    unwind = deepcopy(calls[0]["on_unwind"])
    for call in calls:
        cleanup = call["on_unwind"]["statements"]
        terminal = "UndefinedBehavior" if call_name(call) == "index_mut" else "UnwindResume"
        if cleanup[-1]["kind"] != terminal or any("StorageDead" not in s["kind"] for s in cleanup[:-1]):
            raise ValueError(f"Unexpected cleanup on unwind in {label}")
        cleanup[:] = cleanup[-1:]

    def make(kind):
        return dict(span=span, id=next(uid), kind=kind, comments_before=[])

    live = {n["StorageLive"] for n in walk(loop) if "StorageLive" in n}
    dead = {n["StorageDead"] for n in walk(loop) if "StorageDead" in n}
    if (live | dead) & captured:
        raise ValueError(f"Unexpected loop-local lifetime of an argument in {label}")
    init = [make({"StorageLive": i}) for i in temps if i not in live]
    finish = [make({"StorageDead": i}) for i in temps + inputs if i not in dead]
    ret = make({"Assign": [dict(place(0), ty=output), {"Use": [{"Move": place(value)}, "Yes"]}]})
    indices = [0] + inputs + temps
    block = [make({"StorageLive": 0})] + init + [loop, ret] + finish + [make("Return")]
    renumber(block, {k: i for i, k in enumerate(indices)})
    locals_ = [dict(deepcopy(table[k]), index=i) for i, k in enumerate(indices)]
    locals_[0]["ty"] = output
    helper = deepcopy(function("residue_order"))
    number = len(functions)
    name = module + [ident(label)]
    helper["def_id"] = number
    helper["item_meta"].update(name=name, span=span, source_text=None)
    types = deepcopy([table[i]["ty"] for i in inputs])
    regions = []
    for n in walk(types):
        if "Body" in n:
            regions.append(dict(n))
            del n["Body"]
            n["Var"] = {"Free": len(regions) - 1}
    if len(regions) != count or len(set(r["Body"] for r in regions)) != count:
        raise ValueError(f"Unexpected regions in {label}")
    helper["generics"]["regions"] = helper["generics"]["regions"][:len(regions)]
    helper["signature"].update(inputs=types, output=output)
    inner = dict(span=span, bound_body_regions=body["bound_body_regions"],
                 locals=dict(arg_count=len(inputs), locals=locals_),
                 body=dict(span=span, id=next(uid), statements=block), comments=[])
    helper["body"] = {"Structured": inner}
    functions.append(helper)
    crate["item_names"].append({"key": {"Fun": number}, "value": name})
    crate["short_names"].append({"key": {"Fun": number}, "value": name[-1:]})
    order = crate["ordered_decls"]
    start = order.index({"Fun": {"NonRec": endpoint["def_id"]}})
    order.insert(start, {"Fun": {"NonRec": number}})
    before, after = [], []
    args = [argument(i, make, before, after) for i in inputs]
    generics = dict(regions=regions, types=[], const_generics=[], trait_refs=[])
    fn = {"Regular": dict(kind={"Fun": number}, generics=generics)}
    call = dict(func=fn, args=args, safety="Inherit")
    invoke = make({"Call": dict(call=call, dest=place(value), on_unwind=unwind)})
    seq[position:position] = before + [invoke] + after
    return set(temps)


source, dest = map(Path, sys.argv[1:])
data = json.loads(source.read_bytes())
crate = data["translated"]
functions = crate["fun_decls"]
module = [ident("feelite_decnum"), ident("rounded_power")]
bound, = (i for i, t in enumerate(crate["type_decls"]) if t and
          t["item_meta"]["name"] == module + [ident("Bound")])
field = crate["type_decls"][bound]["kind"]["Struct"][0]
byte = {"Untagged": {"Scalar": {"Integer": {"Unsigned": "U8"}}}}
digits = {"Untagged": {"Slice": [byte, None]}}
if field["name"] != "digits" or not is_digit_ref(field["ty"]["Untagged"]):
    raise ValueError("Expected Bound.digits as a mutable byte slice")
endpoint = function("reciprocal_endpoint")
receiver = endpoint["signature"]["inputs"][0]["Untagged"]["Ref"]
if receiver[2] != "Shared" or receiver[1]["Untagged"]["Adt"]["id"] != bound or \
        {f["def_id"] for f in functions if f and uses_bound(f)} != {endpoint["def_id"], method("prefix")["def_id"]}:
    raise ValueError("Unexpected use of Bound")
read_view("prefix")
field["ty"]["Untagged"]["Ref"][2] = "Shared"
body = endpoint["body"]["Structured"]
steps = body["body"]["statements"]
table = body["locals"]["locals"]
if any(v["borrowck_constraints"] or v["drop_flag_for"] is not None for v in table):
    raise ValueError("Unexpected constraints on reciprocal locals")
uid = itertools.count(1 + max(n["id"] for n in walk(functions)
                              if "span" in n and isinstance(n.get("id"), int)))
first, nested, last = ((n["statements"], s) for n in walk(steps) if "statements" in n
                       for s in n["statements"] if "Loop" in s["kind"])
if not any(n is nested[1] for n in walk(first[1])):
    raise ValueError("Expected a nested subtraction loop")
moved = outline(*first, "divide_digits", ["denominator", "digits", "iter", "q", "remainder"], "q",
                ["next", "copy_within", "from", "index_mut", "residue_order", "is_lt",
                 "subtract_residue", "append_bounded"])
moved.update(outline(*last, "double_digits", ["iter", "carry"], "carry", ["next"]))
for n in walk(body["body"]):
    if "statements" in n:
        n["statements"][:] = [s for s in n["statements"] if not
                              (isinstance(s["kind"], dict) and
                               any(s["kind"].get(k) in moved for k in ("StorageLive", "StorageDead")))]
remaining = [i for i in range(len(table)) if i not in moved]
renumber(steps, {k: i for i, k in enumerate(remaining)})
body["locals"]["locals"] = [dict(table[k], index=i) for i, k in enumerate(remaining)]
dest.write_text(json.dumps(data))
