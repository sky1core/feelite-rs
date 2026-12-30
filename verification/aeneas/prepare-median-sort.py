# SPDX-License-Identifier: Apache-2.0
from copy import deepcopy
import json
from pathlib import Path
import sys

from syntax_llbc import (call, declared, invoke, local, name, nodes, projection, ref_to,
                         require, statements)


def application(ty, types):
    if isinstance(ty, list):
        return [application(t, types) for t in ty]
    if isinstance(ty, dict):
        if "TypeVar" in ty.get("Untagged", {}):
            return types[ty["Untagged"]["TypeVar"]["Free"]]
        return {k: application(v, types) for k, v in ty.items()}
    return ty


def check_comparator(c, f, g, inst):
    item, closure = inst["types"]
    region, ty, mode = item["Untagged"]["Ref"]
    capture = closure["Untagged"]["Adt"]
    struct = c["type_decls"][capture["id"]]
    require(mode == "Shared" and name(c["type_decls"][ty["Untagged"]["Adt"]["id"]]) == "feelite::number::Number"
            and struct["kind"] == {"Struct": []} and struct["item_meta"]["name"] ==
            f["item_meta"]["name"] + [{"Builtin": ["Closure", 0]}], "stateless number comparator")
    ref, = inst["trait_refs"]
    clause, = g["generics"]["trait_clauses"]
    target = ref["skip_binder"]["Untagged"]
    expected = application(clause["trait_"], inst["types"])
    require(dict(ref, skip_binder=target["trait_decl_ref"]) == expected
            and name(c["trait_decls"][expected["skip_binder"]["id"]]) == "core::ops::function::FnMut",
            "sort_by comparison arguments")
    selector = target["kind"]["TraitImpl"]
    impl = c["trait_impls"][selector["id"]]
    method, = impl["methods"]
    implementation = c["fun_decls"][method["skip_binder"]["id"]]
    args = capture["generics"]["regions"]
    require(impl["impl_trait"]["id"] == target["trait_decl_ref"]["id"] and
            impl["impl_trait"]["generics"]["types"][0]["Untagged"]["Adt"]["id"] == capture["id"] and
            selector["generics"]["regions"][:4] == args and args[2:] == [region, region] and
            name(implementation) == name(f) + "::call_mut" and
            implementation["src"]["TraitImpl"]["impl_ref"]["id"] == impl["def_id"],
            "comparator instance")
    return ty, capture["id"], clause["trait_"]["skip_binder"]


def prepare(c):
    f = declared(c, "fun_decls", "eval::builtin_aggregate::aggregate_sort::sort")
    seq = statements(f)
    require(len(seq) == 13, "single comparison sort")
    target = "alloc::slice::sort_by"
    step, ref, g = call(c, seq[6], target)
    invoke(c, seq[6], target, 2, [3, 4])
    inst = ref["generics"]
    item, closure, clause = check_comparator(c, f, g, inst)
    values, = f["signature"]["inputs"]
    outer, array, mode = values["Untagged"]["Ref"]
    inner, element, borrow = array["Untagged"]["Slice"][0]["Untagged"]["Ref"]
    require(mode == "Mut" and borrow == "Shared" and item == element and outer != inner and
            f["generics"]["outlives"] == [{"regions": [], "outlives": [], "skip_binder": [inner, outer]}],
            "sort borrows shared numbers")
    dest, src = ref_to(seq[3], "TwoPhaseMut")
    metadata = seq[3]["kind"]["Assign"][1]["Ref"]["ptr_metadata"]["Read"]
    require(local(dest) == 3 and local(projection(src, "Deref")) == 1 and
            local(projection(metadata, "PtrMetadata")) == 1, "reborrow the full slice")
    for stmt, index, expected in ((seq[5], 4, closure), (seq[10], 0, 0)):
        dest, expr = stmt["kind"]["Assign"]
        ctor, fields = expr["Aggregate"]
        require(local(dest) == index and not fields and ctor["Adt"][0]["id"] == expected
                and ctor["Adt"][1:] == [None, None], "empty comparator and unit return")
    require([s["kind"] for s in seq[:3] + [seq[4]] + seq[7:10] + seq[11:]] ==
            [{"StorageLive": i} for i in (0, 2, 3, 4)] +
            [{"StorageDead": i} for i in (4, 3, 2, 1)] + ["Return"] and
            [s["kind"] for s in step["on_unwind"]["statements"]] == [{"StorageDead": 1}, "UnwindResume"],
            "single sort_by call")

    info = f["body"]["Structured"]["locals"]
    slots = info["locals"]
    require(info["arg_count"] == 1 and len(slots) == 5 and f["signature"]["output"] == g["signature"]["output"]
            and [arg["Move"]["ty"] for arg in step["call"]["args"]] == [slots[i]["ty"] for i in (3, 4)],
            "sort parameters")
    f["signature"] = deepcopy(g["signature"])
    f["generics"] = deepcopy(g["generics"])
    array, compare = f["signature"]["inputs"]
    element = array["Untagged"]["Ref"][1]["Untagged"]["Slice"][0]
    seq[:] = seq[:4] + seq[6:7] + seq[8:]
    inst["trait_refs"][0]["skip_binder"]["Untagged"] = {
        "kind": {"Clause": [{"Free": 0}, {"regions": []}]}, "trait_decl_ref": clause}
    for part in nodes(f["body"]):
        ty = part.get("Untagged", {})
        if "Ref" in ty and ty["Ref"][1] == item:
            require(ty["Ref"][2] == "Shared", "shared sort element")
            part.update(element)
        elif ty.get("Adt", {}).get("id") == closure:
            part.update(compare)
        for key in ("Local", "StorageDead", "StorageLive"):
            if key in part:
                part[key] = [0, 1, 3, 4, 2][part[key]]
    require(inst["types"] == [element, compare], "same sort type arguments")
    info["arg_count"] = 2
    info["locals"] = [dict(slots[i], index=j) for j, i in enumerate((0, 1, 4, 2, 3))]
    info["locals"][2]["name"] = "cmp"


source, output = map(Path, sys.argv[1:])
data = json.loads(source.read_bytes())
prepare(data["translated"])
output.write_text(json.dumps(data, separators=(",", ":")))
