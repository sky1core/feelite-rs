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


def specialize(node):
    if isinstance(node, list):
        return [specialize(x) for x in node]
    if not isinstance(node, dict):
        return node
    if isinstance(node.get("Adt"), dict) and node["Adt"]["id"] == reverse_id:
        iterator, = node["Adt"]["generics"]["types"]
        return deepcopy(iterator["Untagged"])
    return {k: specialize(v) for k, v in node.items()}


def local(table, slot):
    return {"kind": {"Local": slot}, "ty": table[slot]["ty"]}


src, dst, reverse = map(Path, sys.argv[1:])
data = json.loads(src.read_text())
functions = data["translated"]["fun_decls"]
types = data["translated"]["type_decls"]
target = "feelite_decnum::fixed_decimal_coefficient::coefficient_into_decimal"
outer = locate(target)
split = locate("feelite_decnum::decimal_limb::_::split_decimal_blocks")
closure = locate(target + "::_::call_mut")
if digest([source(f) for f in (outer, split, closure)], compact_tuples=True) != (
        "4dc0403abb88f4883ce4e2bf0a3af02e1136884694499ba15d181e9fd371de5c"):
    raise ValueError("Unexpected decimal caller, block loop or captured write")
reverse_id, iter_id, next_back = 10, 11, 151
adapters = [source(functions[i]) for i in (35, 36, 37, 38, next_back)]
if digest(adapters + [types[reverse_id], types[iter_id]], compact_tuples=True) != (
        "6e291a3b1f7a758e91d0b95871165b6d9cfa0dc3b59c55bb64c1a97e49611d16"):
    raise ValueError("Unexpected mutable reverse iterator")

body = specialize(closure["body"]["Structured"])
closure["body"]["Structured"] = body
args = body["locals"]["locals"]
code = body["body"]["statements"]
for index, dest, origin in ((31, 7, 8), (33, 6, 7)):
    code[index]["kind"] = {"Assign": [
        local(args, dest), {"Use": [{"Move": local(args, origin)}, "Yes"]}]}
step = code[37]["kind"]["Loop"]["statements"][5]["kind"]["Call"]["call"]["func"]["Regular"]
iterator = args[15]["ty"]["Untagged"]["Adt"]
step["kind"] = {"Fun": next_back}
step["generics"] = {
    "regions": iterator["generics"]["regions"] + step["generics"]["regions"],
    "types": iterator["generics"]["types"], "const_generics": [], "trait_refs": []}

reverse.write_text(json.dumps(data))

block = split["body"]["Structured"]
slots = block["locals"]["locals"]
tail = block["body"]["statements"]
pair = deepcopy(code[38]["kind"]["Assign"][0]["ty"])
record = pair["Untagged"]["Adt"]
record["generics"]["types"] = [slots[0]["ty"], slots[2]["ty"]]
slots[0]["ty"] = pair
split["signature"]["output"] = pair
head = tail[28]["kind"]["Assign"][1]["Use"][0]
capture = tail[32]["kind"]["Drop"]["place"]
tail[28]["kind"] = {"Assign": [local(slots, 0), {"Aggregate": [
    {"Adt": [record, None, None]}, [head, {"Move": capture}]]}]}
del tail[32]
outer["body"] = "Opaque"
dst.write_text(json.dumps(data))
