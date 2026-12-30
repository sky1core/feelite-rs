# SPDX-License-Identifier: Apache-2.0
from copy import deepcopy
from pathlib import Path
import json
import sys


from llbc_digest import digest


def source(f):
    return (f["item_meta"]["name"], f["generics"], f["signature"], f["body"])


def locate(name):
    f, = (v for v in functions if v and
          [x.get("Ident", ["_"])[0] for x in v["item_meta"]["name"]] == name.split("::"))
    return f


def check_call(stmt, name):
    ident = stmt["kind"]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"]
    if functions[ident] != locate(name):
        raise ValueError(f"Expected call to {name}")


def specialize(value):
    if isinstance(value, list):
        return [specialize(x) for x in value]
    if not isinstance(value, dict):
        return value
    if isinstance(value.get("Adt"), dict) and value["Adt"]["id"] == reverse_id:
        return deepcopy(iterator["Untagged"])
    if value.get("id") == option_id and "builtin" in value:
        value = deepcopy(value)
        value["generics"]["types"] = [locals_[12]["ty"]]
    out = {}
    for key, field in value.items():
        if key in ("Local", "StorageDead", "StorageLive"):
            out[key] = slots[field]
        elif key == "Body":
            out[key] = caller["bound_body_regions"] + field
        else:
            out[key] = specialize(field)
    return out


src, dst = map(Path, sys.argv[1:])
data = json.loads(src.read_text())
functions = data["translated"]["fun_decls"]
path = "feelite_decnum::div_word::"
outer = locate(path + "div_word_in_place")
helper = locate(path + "divide_words")
closure = locate(path + "div_word_in_place::_::call_mut")
step = locate("core::slice::iter::_::next_back")
if digest([source(f) for f in (outer, helper, closure, step)]) != (
        "b61d258905c933b256f36177c2efe77e995feb067ef8b4bab39273e9576ba0e4"):
    raise ValueError("Unexpected iterator, capture, division loop or writeback")
caller = outer["body"]["Structured"]
body = deepcopy(helper["body"]["Structured"])
capture = closure["body"]["Structured"]["body"]["statements"]
entry = caller["body"]["statements"]
code = body["body"]["statements"]
loop = code[14]["kind"]["Loop"]
items = loop["statements"]
args = caller["locals"]["locals"]
locals_ = body["locals"]["locals"]
iterator = args[4]["ty"]
reverse_id = locals_[7]["ty"]["Untagged"]["Adt"]["id"]
option_id = locals_[8]["ty"]["Untagged"]["Adt"]["id"]
check_call(entry[5], "core::slice::_::iter_mut")
check_call(entry[9], "core::iter::traits::iterator::Iterator::map")
check_call(entry[14], path + "divide_words")
check_call(items[5], "core::iter::adapters::rev::_::next")
check_call(items[19], path + "divide_limb")
if step["src"]["TraitImpl"]["impl_ref"]["id"] != 10 or closure["src"]["TraitImpl"]["impl_ref"]["id"] != 7:
    raise ValueError("Unexpected mutable iterator or map closure implementation")

next_call = items[5]["kind"]["Call"]["call"]["func"]["Regular"]
next_call["kind"] = {"Fun": step["def_id"]}
borrow = next_call["generics"]["regions"]
next_call["generics"] = {"regions": [{"Body": 0}, *borrow], "types": [locals_[3]["ty"]],
                         "const_generics": [], "trait_refs": []}
for i, original in ((5, 9), (19, 14)):
    items[i]["kind"]["Call"]["on_unwind"] = deepcopy(entry[original]["kind"]["Call"]["on_unwind"])

quotient, move = items[11]["kind"]["Assign"]
slot = move["Use"][0]["Move"]["kind"]["Projection"][0]
slot["ty"] = locals_[12]["ty"]
move["Use"][0]["Move"] = slot
read = deepcopy(capture[4]["kind"]["Assign"][1])
read["Use"][0]["Copy"][0]["kind"]["Projection"][0] = deepcopy(quotient)
items[9]["kind"]["Assign"][1] = read
loop["statements"] = items[:8] + items[10:12] + items[8:10] + items[12:]

slots = {0: 0, 1: 1, 2: 2, 3: 3, 7: 4, **{i: i - 2 for i in range(8, len(locals_))}}
table = args[:3] + [locals_[3]] + args[4:6] + specialize(locals_[8:])
for i, local in enumerate(table):
    local["index"] = i
caller["locals"]["locals"] = table
caller["body"]["statements"] = (entry[:7] + specialize(code[2:4] + code[14:17] + code[21:23])
                                 + [entry[11]] + entry[17:])
caller["bound_body_regions"] += body["bound_body_regions"]
closure["body"] = "Opaque"
dst.write_text(json.dumps(data))
