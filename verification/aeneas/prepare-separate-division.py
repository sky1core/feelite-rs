# SPDX-License-Identifier: Apache-2.0
from copy import deepcopy
from pathlib import Path
import json
import sys


from llbc_digest import digest


def source(f):
    return (f["item_meta"]["name"], f["generics"], f["signature"], f["body"])


def function(statements, index):
    return statements[index]["kind"]["Call"]["call"]["func"]["Regular"]


def implementation(ref):
    return ref["skip_binder"]["Untagged"]["kind"]["TraitImpl"]["generics"]


def region(ty):
    lifetime, = ty["Untagged"]["Adt"]["generics"]["regions"]
    return lifetime["Body"]


def specialize(node):
    if isinstance(node, list):
        return [specialize(v) for v in node]
    if not isinstance(node, dict):
        return node
    if isinstance(node.get("Adt"), dict) and node["Adt"]["id"] == reverse_id:
        return deepcopy(iterator["Untagged"])
    result = {}
    for key, value in node.items():
        if key in ("StorageLive", "StorageDead", "Local"):
            result[key] = slots[value]
        elif key == "Body":
            result[key] = outer["bound_body_regions"] + value
        else:
            result[key] = specialize(value)
    if node.get("builtin") == "Tuple":
        types = result["generics"]["types"]
        if len(types) == 2 and "Ref" in types[1]["Untagged"] and types[0] == scalar:
            types[0] = shared
    return result


def remap(node):
    if isinstance(node, dict):
        if "Body" in node:
            node["Body"] = regions[node["Body"]]
        else:
            for v in node.values():
                remap(v)
    if isinstance(node, list):
        for v in node:
            remap(v)


src, dst = map(Path, sys.argv[1:])
data = json.loads(src.read_text())
functions = data["translated"]["fun_decls"]
types = data["translated"]["type_decls"]
caller, helper, closure, step, limb = [functions[i] for i in (12, 26, 28, 160, 150)]
if digest([source(f) for f in (caller, helper, closure, step, limb)]) != (
        "6dfa2c07156627fe470d585f071202e7cf26b43aeb49a5695c08ee2a31b6465a"):
    raise ValueError("Unexpected writer, separate loop, map, zip step or scalar division")
adapters = [source(functions[i]) for i in (21, 22, 7, 23, 24, 25, 149, 163, 168)]
if digest(adapters + [types[i] for i in (0, 4, 7, 8, 9, 36)]) != (
        "e1d8604d5221eac69c2f8653c0e48f4d9dfda1411f7992125973d828d3ccfeb7"):
    raise ValueError("Unexpected slice, zip or reverse iterator")

outer = caller["body"]["Structured"]
inner = deepcopy(helper["body"]["Structured"])
capture = closure["body"]["Structured"]["body"]["statements"]
entry = outer["body"]["statements"]
body = inner["body"]["statements"]
args = outer["locals"]["locals"]
locals_ = inner["locals"]["locals"]
scalar = locals_[3]["ty"]
iterator = args[5]["ty"]
reverse_id = locals_[7]["ty"]["Untagged"]["Adt"]["id"]
left, right = map(region, iterator["Untagged"]["Adt"]["generics"]["types"])
shared = {"Untagged": {"Ref": [{"Body": left}, scalar, "Shared"]}}
mapped, = function(entry, 37)["generics"]["trait_refs"]
zipped = implementation(mapped)["trait_refs"][0]
traits = deepcopy(implementation(zipped))
items = traits["types"]
regions = {region(items[0]): left, region(items[1]): right}
remap(traits)
for ty, idx in zip(items[2:], (left, left, right, right), strict=True):
    ty["Untagged"]["Ref"][0] = {"Body": idx}

slots = {0: 0, 2: 2, 3: 4, 7: 5, **{i: i + 7 for i in range(8, len(locals_))}}
table = args[:4] + [locals_[3]] + args[5:15] + specialize(locals_[8:])
for index, local in enumerate(table):
    local["index"] = index
for index in (5, 19):
    body[14]["kind"]["Loop"]["statements"][index]["kind"]["Call"]["on_unwind"] = None
loop = specialize(body[14])
code = loop["kind"]["Loop"]["statements"]
for index, original in ((5, 32), (19, 37)):
    code[index]["kind"]["Call"]["on_unwind"] = deepcopy(entry[original]["kind"]["Call"]["on_unwind"])
next_call = function(code, 5)
traits["regions"] = next_call["generics"]["regions"]
next_call["kind"] = {"Fun": step["def_id"]}
next_call["generics"] = traits
operand = code[9]["kind"]["Assign"][1]["Use"][0]["Copy"][0]
operand["ty"] = shared
read = deepcopy(capture[4]["kind"]["Assign"][1])
read["Use"][0]["Copy"][0]["kind"]["Projection"][0] = operand
code[9]["kind"]["Assign"][1] = read
outer["locals"]["locals"] = table
outer["body"]["statements"] = (entry[:30] + specialize(body[2:4]) + [loop]
                               + specialize(body[15:17] + body[21:23])
                               + [entry[34], entry[39]] + entry[41:])
outer["bound_body_regions"] += inner["bound_body_regions"]
closure["body"] = "Opaque"
dst.write_text(json.dumps(data))
