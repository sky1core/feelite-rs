# SPDX-License-Identifier: Apache-2.0
from copy import deepcopy
import json
from pathlib import Path
import sys


def nodes(value):
    if isinstance(value, list):
        for field in value:
            yield from nodes(field)
    if isinstance(value, dict):
        yield value
        for field in value.values():
            yield from nodes(field)


def arguments(regions):
    return {"regions": regions, "types": [], "const_generics": [], "trait_refs": []}


def name(item):
    return [p.get("Ident", ["_"])[0] for p in item["item_meta"]["name"]]


source, out = map(Path, sys.argv[1:])
data = json.loads(source.read_text())
crate = data["translated"]
functions = crate["fun_decls"]
split, = (f for f in functions if f and name(f) == [
    "feelite_decnum", "decimal_limb", "_", "split_decimal_blocks"])
caller, = (f for f in functions if f and any(
    node.get("Fun") == split["def_id"] for node in nodes(f["body"])))
site, = (n["Regular"] for n in nodes(caller["body"])
         if n.get("Regular", {}).get("kind") == {"Fun": split["def_id"]})
args = site["generics"]
capture, = deepcopy(args["types"])
adt = capture["Untagged"]["Adt"]
closure = crate["type_decls"][adt["id"]]
regions = adt["generics"]["regions"]
params = closure["generics"]
free = [{"Var": {"Free": r["index"]}} for r in params["regions"]]
if (closure["item_meta"]["name"] != caller["item_meta"]["name"] + [{"Builtin": ["Closure", 0]}]
        or len(free) != len(regions) or adt["generics"] != arguments(regions)
        or args["regions"] or args["const_generics"]):
    raise ValueError("Expected a single capture argument of the decimal block caller")
adt["generics"] = arguments(free)

bound, = args["trait_refs"]
instance = bound["skip_binder"]["Untagged"]
implementation = instance["kind"]["TraitImpl"]
impl = crate["trait_impls"][implementation["id"]]
trait = impl["impl_trait"]
method, = impl["methods"]
call = method["skip_binder"]
callback = functions[call["id"]]
if (name(crate["trait_decls"][trait["id"]]) != ["core", "ops", "function", "FnMut"]
        or implementation["generics"] != arguments(regions) or impl["generics"] != params
        or call["generics"] != arguments(free + [{"Var": {"Bound": [0, 0]}}])
        or name(callback)[-1] != "call_mut"
        or callback["src"]["TraitImpl"]["impl_ref"]["id"] != implementation["id"]):
    raise ValueError("Expected the FnMut implementation of the captured closure")
at_site = deepcopy(trait)
at_site["generics"]["types"][0] = args["types"][0]
if instance["trait_decl_ref"] != at_site:
    raise ValueError("Wrong FnMut arguments at the decimal block call")

generic = split["generics"]
parameter, = generic["types"]
clause, = generic["trait_clauses"]
variable = {"TypeVar": {"Free": parameter["index"]}}
if (generic["regions"] or generic["const_generics"] or generic["outlives"]
        or generic["trait_type_constraints"] or split["signature"]["inputs"][1]["Untagged"] != variable):
    raise ValueError("Unexpected generic decimal block signature")
for part in (clause, split["signature"]["inputs"], split["body"]):
    for node in list(nodes(part)):
        if node == variable:
            node.clear()
            node.update(deepcopy(capture["Untagged"]))
if clause["trait_"]["skip_binder"] != trait:
    raise ValueError("Specialized FnMut does not match the bound")
split["generics"] = params
site["generics"] = arguments(regions)

resolved = 0
for node in nodes(split["body"]):
    pointer = node.get("Regular")
    if not pointer or "Trait" not in pointer["kind"]:
        continue
    reference, slot = pointer["kind"]["Trait"]
    region, = pointer["generics"]["regions"]
    if (slot != 0 or reference["Untagged"] != {
            "kind": {"Clause": [{"Free": clause["clause_id"]}, {"regions": []}]},
            "trait_decl_ref": trait} or pointer["generics"] != arguments([region])):
        raise ValueError("Unexpected use of a trait inside the decimal block loop")
    pointer["kind"] = {"Fun": call["id"]}
    pointer["generics"] = arguments(free + [region])
    resolved += 1
if resolved != 2:
    raise ValueError("Expected one closure call in each copy of the block step")

order = crate["ordered_decls"]
item = {"Fun": {"NonRec": split["def_id"]}}
order.remove(item)
order.insert(order.index({"Fun": {"NonRec": caller["def_id"]}}), item)
out.write_text(json.dumps(data))
