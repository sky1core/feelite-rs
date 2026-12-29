# SPDX-License-Identifier: Apache-2.0
from copy import deepcopy
from pathlib import Path
import json
import sys


def walk(x):
    if isinstance(x, dict):
        yield x
        for value in x.values():
            yield from walk(value)
    elif isinstance(x, list):
        for value in x:
            yield from walk(value)


def ident(name):
    return {"Ident": [name, 0]}


def uses(nodes):
    return {n["Local"] for n in walk(nodes) if "Local" in n}


def partition(function, args, steps):
    body = function["body"]["Structured"]
    table = body["locals"]["locals"]
    if uses(steps) & {1, 2, 3, 4} != set(args) & {1, 2, 3, 4}:
        raise ValueError("Unexpected multiply_assign argument use")
    order = [0, *args, *sorted(uses(steps) - set(args) - {0})]
    remap = {old: i for i, old in enumerate(order)}
    excluded = [{k: i} for i in range(len(table)) if i not in remap for k in ("StorageLive", "StorageDead")]
    if any(table[i]["borrowck_constraints"] or table[i]["drop_flag_for"] is not None for i in order):
        raise ValueError("Constrained multiplication local")
    body["locals"] = dict(arg_count=len(args), locals=[
        dict(table[old], index=i) for i, old in enumerate(order)])
    signature = function["signature"]
    signature["inputs"] = [signature["inputs"][i - 1] if i <= 4 else table[i]["ty"] for i in args]
    body["body"]["statements"] = steps
    for node in walk(body["body"]):
        if "statements" in node:
            node["statements"][:] = [s for s in node["statements"]
                                     if s["kind"] not in excluded]
        for key in ("Local", "StorageLive", "StorageDead"):
            if key in node:
                node[key] = remap[node[key]]


def shared_view(crate, function, steps):
    fields = crate["type_decls"][bound]["kind"]["Struct"]
    ptr = fields[0]["ty"]["Untagged"]["Ref"]
    if fields[0]["name"] != "digits" or ptr[1] != digits or ptr[2] != "Mut":
        raise ValueError("Expected Bound.digits as a mutable byte slice")
    ptr[2] = "Shared"
    prefix = crate["fun_decls"][prefix_id]
    receiver = prefix["signature"]["inputs"][0]["Untagged"]["Ref"]
    if receiver[2] != "Shared" or receiver[1]["Untagged"]["Adt"]["id"] != bound:
        raise ValueError("Expected a shared Bound::prefix receiver")
    borrows = [n["Ref"] for n in walk(prefix["body"]) if isinstance(n.get("Ref"), dict)]
    if any(b["kind"] != "Shared" for b in borrows):
        raise ValueError("Expected read-only digit access")
    access, = (b for b in borrows if uses(b) == {1})
    src, op = access["place"]["kind"]["Projection"]
    meta, m = access["ptr_metadata"]["Read"]["kind"]["Projection"]
    target, field = src["kind"]["Projection"]
    base, deref = target["kind"]["Projection"]
    if access["kind"] != "Shared" or op != "Deref" or m != "PtrMetadata" or src != meta or \
            field != {"Field": [None, 0]} or deref != "Deref" or base["kind"] != {"Local": 1}:
        raise ValueError("Expected a shared read of the same digit slice and length")
    refs = [n["Ref"] for n in walk(prefix["body"]) if isinstance(n.get("Ref"), list)
            and n["Ref"][1:] == [digits, "Mut"]]
    if set(map(id, refs)) != {id(n["ty"]["Untagged"]["Ref"]) for n in (src, meta)}:
        raise ValueError("Unexpected mutable digit reference")
    for ref in refs:
        ref[2] = "Shared"
    self_ty = function["signature"]["inputs"][0]
    table = function["body"]["Structured"]["locals"]["locals"]
    self_types = [self_ty, table[1]["ty"]] + [n["ty"] for n in walk(steps)
                                            if n.get("kind") == {"Local": 1}]
    for ty in self_types:
        ref = ty["Untagged"]["Ref"]
        if ref[1]["Untagged"]["Adt"]["id"] != bound or ref[2] != "Mut":
            raise ValueError("Unexpected receiver in multiply_assign")
        ref[2] = "Shared"


def build(read_only, output):
    data = deepcopy(raw)
    crate = data["translated"]
    function = crate["fun_decls"][method]
    body = function["body"]["Structured"]
    seq = body["body"]["statements"]
    table = body["locals"]["locals"]
    if read_only:
        steps = seq[:cut] + seq[done:]
        shared_view(crate, function, steps)
        result = table[0]["ty"]
        result["Untagged"]["Adt"]["generics"]["types"] = [table[i]["ty"] for i in values]
        function["signature"]["output"] = result
        lhs, rhs = seq[done]["kind"]["Assign"]
        lhs["ty"] = deepcopy(result)
        rhs["Aggregate"][0]["Adt"][0] = deepcopy(result["Untagged"]["Adt"])
        rhs["Aggregate"][1] = [{"Move": {"kind": {"Local": i}, "ty": table[i]["ty"]}}
                               for i in values]
        args = [1, 2, 4]
    else:
        steps = seq[:init] + seq[cut:]
        args = [1, 3, 4, *values]
        params = function["generics"]
        regions = params["regions"]
        if len(regions) != 5 or [n["Free"] for n in walk(params["outlives"]) if "Free" in n] != [0, 1, 3, 2]:
            raise ValueError("Expected the receiver and rhs lifetime constraints")
        params["outlives"] = params["outlives"][:1]
        params["regions"] = [regions[0], regions[1], dict(regions[4], index=2)]
        ring = function["signature"]["inputs"][3]["Untagged"]["Ref"]
        if ring != [{"Var": {"Free": 4}}, digits, "Mut"]:
            raise ValueError("Expected an independent mutable ring")
        ring[0]["Var"]["Free"] = 2
    partition(function, args, steps)
    output.write_text(json.dumps(data))


source, read_path, write_path = map(Path, sys.argv[1:])
raw = json.loads(source.read_bytes())
crate = raw["translated"]
functions = crate["fun_decls"]
module = [ident("feelite_decnum"), ident("rounded_power")]
bound, = (i for i, t in enumerate(crate["type_decls"]) if t and
          t["item_meta"]["name"] == module + [ident("Bound")])
digits = {"Untagged": {"Slice": [{"Untagged": {"Scalar": {"Integer": {"Unsigned": "U8"}}}}, None]}}
active = {f["item_meta"]["name"][-1]["Ident"][0]: i for i, f in enumerate(functions)
          if f and f["body"] and "Structured" in f["body"]}
if len([f for f in functions if f and f["body"] and "Structured" in f["body"]]) != 2 or \
        set(active) != {"multiply_assign", "prefix"}:
    raise ValueError("Expected exactly two transparent multiplication methods")
method, prefix_id = active["multiply_assign"], active["prefix"]
body = functions[method]["body"]["Structured"]
table = body["locals"]["locals"]
seq = body["body"]["statements"]
if body["locals"]["arg_count"] != 4 or [v["name"] for v in table[1:5]] != ["self", "rhs", "side", "ring"]:
    raise ValueError("Unexpected multiplication arguments")
indices = {v["name"]: v["index"] for v in table if v["name"]}
values = [indices[key] for key in ("exp", "position", "lost")]
if any("Scalar" not in table[i]["ty"]["Untagged"] for i in values):
    raise ValueError("Expected scalar multiplication results")
cut, = (i for i, s in enumerate(seq) if s["kind"] == {"StorageLive": indices["precision"]})
init = next(i for i, s in enumerate(seq) if "StorageLive" not in s["kind"])
done, = (i for i, s in enumerate(seq) if "Assign" in s["kind"] and
         s["kind"]["Assign"][0]["kind"] == {"Local": 0})
if not init < cut < done or uses(seq[:cut]) & uses(seq[cut:]) != {1, 4, *values}:
    raise ValueError("Unexpected live values between reading and writing")
if seq[-1]["kind"] != "Return" or any("StorageDead" not in s["kind"] for s in seq[done + 1:-1]) or \
        seq[done]["kind"]["Assign"][1]["Aggregate"][1]:
    raise ValueError("Expected an empty return and local cleanup")
calls = [n["Call"] for n in walk(seq[:cut]) if "Call" in n]
callees = [functions[n["call"]["func"]["Regular"]["kind"]["Fun"]]["item_meta"]["name"][-1]
           for n in calls]
if callees != [ident(name) for name in ("unwrap_or", "prefix", "prefix", "multiply_prefix")]:
    raise ValueError("Unexpected source calls in multiply_assign")
for s in seq[:cut]:
    k = s["kind"]
    if not isinstance(k, dict) or not set(k) <= {"StorageLive", "StorageDead", "Borrowck", "Assign", "Call"}:
        raise ValueError("Unexpected control flow while reading multiplication inputs")
    if "Call" in k and "Local" not in k["Call"]["dest"]["kind"]:
        raise ValueError("Unexpected call destination in multiplication inputs")
    if "Assign" in k:
        target, op = k["Assign"]
        if "Local" not in target["kind"] or target["kind"]["Local"] <= 4:
            raise ValueError("Unexpected write through a multiplication input")
        if "Ref" in op and op["Ref"]["kind"] != "Shared" and not (
                op["Ref"]["kind"] == "TwoPhaseMut" and uses(op) == {4}):
            raise ValueError("Unexpected mutable borrow in multiplication inputs")
build(True, read_path)
build(False, write_path)
