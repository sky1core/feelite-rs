# SPDX-License-Identifier: Apache-2.0
from copy import deepcopy
import json
from pathlib import Path
import sys


from llbc_digest import digest


def source(f):
    return [f["item_meta"]["name"], f["generics"], f["signature"], f["body"]]


def calls(node):
    if isinstance(node, dict):
        if "Call" in node and isinstance(node["Call"], dict):
            yield node["Call"]["call"]
        for value in node.values():
            yield from calls(value)
    elif isinstance(node, list):
        for value in node:
            yield from calls(value)


def args(ty):
    return ty["Untagged"]["Adt"]["generics"]


def pass_through(f):
    pair, = args(f["signature"]["inputs"][1])["types"]
    items = args(pair)["types"][1]
    target = (args(items)["types"][1] if ordered else items)["Untagged"]["Ref"]
    start = 4 if ordered else 2
    result = args(f["signature"]["output"])["types"][-1]["Untagged"]["Ref"]
    if (target[2] != "Mut" or target[1:] != result[1:] or
            [target[0], result[0]] != [{"Var": {"Free": i}} for i in (start, start + 1)]):
        raise ValueError("Unexpected callback target reference")
    result[0] = deepcopy(target[0])


def substitute(node, types, shift=0):
    if isinstance(node, list):
        return [substitute(v, types, shift) for v in node]
    if not isinstance(node, dict):
        return node
    if node.keys() == {"TypeVar"}:
        return deepcopy(types[node["TypeVar"]["Free"]]["Untagged"])
    if shift and node.keys() == {"Var"}:
        return {"Var": {"Free": node["Var"]["Free"] + shift}}
    return {k: substitute(v, types, shift) for k, v in node.items()}


def specialize(call, original, name, types):
    f = deepcopy(functions[original])
    if f["body"] != "Opaque":
        raise ValueError("Expected the standard iterator signature only")
    index = len(functions)
    f["def_id"] = index
    f["src"] = "Normal"
    f["item_meta"]["name"] = [{"Ident": [n, 0]} for n in ("core", "iter", "adapters", "map", name)]
    crate["item_names"].append({"key": {"Fun": index}, "value": f["item_meta"]["name"]})
    local = f["generics"]["regions"]
    for r in local:
        r["index"] += 1
    f["signature"] = substitute(f["signature"], types, 1)
    outlives = substitute(f["generics"]["outlives"], types, 1)
    f["generics"] = deepcopy(combine["generics"])
    f["generics"]["regions"].extend(local)
    f["generics"]["outlives"] = outlives
    functions.append(f)
    order.insert(order.index(entry), {"Fun": {"NonRec": index}})
    call["kind"] = {"Fun": index}
    call["generics"] = dict(regions=[lifetime] + call["generics"]["regions"],
                            types=parameters, const_generics=[], trait_refs=[])


ordered = sys.argv[1:2] == ["--ordered"]
src, dst = map(Path, sys.argv[2:] if ordered else sys.argv[1:])
data = json.loads(src.read_text())
crate = data["translated"]
functions = crate["fun_decls"]
if ordered:
    outer, combine, visit, once = [functions[i] for i in (12, 26, 33, 172)]
    if digest([source(f) for f in (outer, combine, visit, once)]) != (
            "20cf80cfe98847f537599906b9eda9a44e3585d9c8253a58188aed1aa97c959f"):
        raise ValueError("Unexpected ordered combination, word loop or callback moves")
    adapters = [source(functions[i]) for i in (7, 9, 5, 21, 22, 23, 24, 25, 160, 163, 169, 170, 171)]
    if digest(adapters + [crate["type_decls"][i] for i in (7, 8, 9, 10, 11, 12, 13)]) != (
            "189a6c01486005ce9d73e0b05b702b08e530e69fece22904ca0c31a7653bda4a"):
        raise ValueError("Unexpected ordered slices, Zip fields, adapters or closure environment")
    moves = ((2, 3, 2, [0]), (8, 6, 3, [1, 1]), (26, 13, 6, []))
    result, slot, into, step_id = 27, 13, 160, 163
else:
    outer, combine, visit, once = [functions[i] for i in (12, 32, 39, 163)]
    if digest([source(f) for f in (outer, combine, visit, once)]) != (
            "a94a41770be40368d872587939480210d3057837350215b5aea459b7127f31b8"):
        raise ValueError("Unexpected signed addition, word loop or callback moves")
    adapters = [source(functions[i]) for i in (29, 30, 31, 149, 152)]
    if digest(adapters + [crate["type_decls"][i] for i in (11, 12, 13, 14)]) != (
            "6e6df3536fdcbd6a98cece105da6670d7518d6026d19310bf466d651227a7d7a"):
        raise ValueError("Unexpected mutable slice, enumerate, map or closure environment")
    moves = ((2, 3, 2, [0]), (6, 5, 3, [1]), (48, 26, 5, []))
    result, slot, into, step_id = 49, 26, 149, 152

body = visit["body"]["Structured"]["body"]["statements"]
for index, dest, origin, fields in moves:
    place, value = body[index]["kind"]["Assign"]
    moved = value["Use"][0]["Move"]["kind"]
    for field in fields:
        base, projection = moved["Projection"]
        if projection != {"Field": [None, field]}:
            raise ValueError("Unexpected target projection")
        moved = base["kind"]
    if place["kind"] != {"Local": dest} or moved != {"Local": origin}:
        raise ValueError("Unexpected target move")
returned, aggregate = body[result]["kind"]["Assign"]
if (returned["kind"] != {"Local": 0} or
        aggregate["Aggregate"][1][2]["Move"]["kind"] != {"Local": slot}):
    raise ValueError("The returned target must be the input slot")
pass_through(visit)
pass_through(once)

site, = (c for c in calls(outer["body"]) if c["func"]["Regular"]["kind"] == {"Fun": combine["def_id"]})
pointer = site["func"]["Regular"]
instance, = pointer["generics"]["trait_refs"]
impl = instance["skip_binder"]["Untagged"]["kind"]["TraitImpl"]
actual, = pointer["generics"]["types"]
indexed, callback = args(actual)["types"]
iterator, = args(indexed)["types"]
if ordered:
    source_regions = [args(t)["regions"][0] for t in args(iterator)["types"]]
    actual_regions = args(callback)["regions"][3:6]
else:
    source_regions = args(iterator)["regions"]
    actual_regions = args(callback)["regions"][2:4]
if actual_regions != source_regions + pointer["generics"]["regions"]:
    raise ValueError("Unexpected map input and returned lifetimes")
mapped = deepcopy(site["args"][0]["Move"]["ty"])
indexed, closure = args(mapped)["types"]
iterator, = args(indexed)["types"]
lifetime = {"Var": {"Free": 0}}
environment = {"Untagged": {"TypeVar": {"Free": 0}}}
parameters = [environment]
actuals = [closure]
if ordered:
    shared, mutable = args(iterator)["types"]
    actuals.append(shared)
    parameters.append({"Untagged": {"TypeVar": {"Free": 1}}})
    args(iterator)["types"][0] = parameters[1]
    generics = combine["generics"]["types"]
    generics.append(dict(generics[0], index=1, name="A"))
else:
    mutable = iterator
pointer["generics"] = dict(regions=args(mutable)["regions"], types=actuals,
                           const_generics=[], trait_refs=[])
args(mutable)["regions"] = [lifetime]
args(mapped)["types"][1] = environment

bound, = combine["generics"]["trait_clauses"]
_, item = bound["trait_"]["skip_binder"]["generics"]["types"]
combine["generics"]["trait_clauses"] = []
combine["generics"]["types"][0]["name"] = "F"
for key in ("signature", "body"):
    combine[key] = substitute(combine[key], [mapped])
into_iter, step, _ = [c["func"]["Regular"] for c in calls(combine["body"])]
trait, slot = step["kind"]["Trait"]
method = crate["trait_impls"][impl["id"]]["methods"][slot]["skip_binder"]["id"]
if (method != step_id or into_iter["kind"] != {"Fun": into} or
        trait["Untagged"]["trait_decl_ref"]["generics"]["types"] != [mapped, item]):
    raise ValueError("Unexpected iterator method or item type")
order = crate["ordered_decls"]
entry = {"Fun": {"NonRec": combine["def_id"]}}
order.remove(entry)
order.insert(order.index({"Fun": {"NonRec": outer["def_id"]}}), entry)
suffix = "ordered" if ordered else "signed"
specialize(step, method, "next_" + suffix, [item, indexed, environment])
specialize(into_iter, into_iter["kind"]["Fun"], "into_iter_" + suffix, [mapped])
dst.write_text(json.dumps(data))
