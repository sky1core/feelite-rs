# SPDX-License-Identifier: Apache-2.0
from copy import deepcopy
from itertools import count
import json
from pathlib import Path
import sys


def require(condition, what):
    if not condition:
        raise ValueError("Unexpected Program " + what)


def name(item):
    return "::".join(x["Ident"][0] for x in item["item_meta"]["name"] if "Ident" in x)


def nodes(x):
    if isinstance(x, dict):
        yield x
        for v in x.values():
            yield from nodes(v)
    if isinstance(x, list):
        for v in x:
            yield from nodes(v)


def adt(t):
    return t["Untagged"]["Adt"]


def shared(t):
    _, target, access = t["Untagged"]["Ref"]
    require(access == "Shared", "mutable projection")
    return target


def events(f):
    return [s["kind"] for s in f["body"]["Structured"]["body"]["statements"]
            if not isinstance(s["kind"], dict) or not set(s["kind"]) & {"StorageLive", "StorageDead"}]


def singleton(t):
    pair = adt(t)
    require(pair["builtin"] == "Tuple", "tuple input")
    arg, = pair["generics"]["types"]
    return arg


def forwarded(arg):
    pair, field = arg["Move"]["kind"]["Projection"]
    require(pair["kind"] == {"Local": 2} and field == {"Field": [None, 0]}, "forwarded argument")


def item_target(t):
    ref = t["FnDef"]
    item = ref.get("skip_binder", ref)
    params = item["generics"]
    require(not params["types"] and not params["const_generics"] and not params["trait_refs"]
            and not ref.get("outlives"), "function item parameters")
    return item["kind"]["Fun"]


def unit_site(c, f, path, target):
    fid = target["def_id"]
    functions = c["fun_decls"]
    types = c["type_decls"]
    body = f["body"]["Structured"]
    statements = body["body"]["statements"]
    index, = (i for i, s in enumerate(statements) if "Call" in s["kind"] and
              any("FnDef" in v and item_target(v) == fid for v in nodes(s["kind"]["Call"]["call"]["args"])))
    stmt = statements[index]
    op = stmt["kind"]["Call"]
    func = op["call"]["func"]["Regular"]
    data, item = op["call"]["args"]
    params = func["generics"]
    instance, drop = [r["skip_binder"]["Untagged"] for r in params["trait_refs"]]
    trait = instance["trait_decl_ref"]
    impl = c["trait_impls"][instance["kind"]["TraitImpl"]["id"]]
    method, = impl["methods"]
    adapter = functions[method["skip_binder"]["id"]]
    mapper, args, result = trait["generics"]["types"]
    signature = adapter["signature"]
    const = item["Const"]["Untagged"]
    require(name(functions[func["kind"]["Fun"]]) == path and
            name(c["trait_decls"][trait["id"]]) == "core::ops::function::FnOnce" and
            drop["kind"]["BuiltinOrAuto"]["builtin_data"] == "NoopDestruct" and
            trait["id"] == impl["impl_trait"]["id"] and
            impl["impl_trait"]["generics"]["types"] == signature["inputs"] + [signature["output"]] and
            mapper == params["types"][-1] == const["ty"] == signature["inputs"][0] and
            item_target(const["kind"]) == item_target(mapper["Untagged"]) == fid and
            signature["abi"] == "RustCall" and target["signature"]["abi"] == "Rust" and
            result == signature["output"] == target["signature"]["output"], "function instance")
    invoke, end = events(adapter)
    call = invoke["Call"]
    arg, = call["call"]["args"]
    forwarded(arg)
    require(end == "Return" and call["dest"]["kind"] == {"Local": 0} and
            call["call"]["func"]["Regular"]["kind"] == {"Fun": fid}, "function forwarding")
    source = adt(data["Move"]["ty"])
    dest = op["dest"]["ty"]
    payload, = target["signature"]["inputs"]
    if path == "core::result::map_err":
        ok, error, converted, _ = params["types"]
        require(name(types[source["id"]]) == "core::result::Result" and
                source["generics"]["types"] == [ok, error] and adt(dest)["id"] == source["id"] and
                adt(dest)["generics"]["types"] == [ok, converted] and converted == result and
                singleton(args) == singleton(signature["inputs"][1]) == arg["Move"]["ty"] == payload == error,
                "result projection")
        make, done = events(target)
        slot, value = make["Assign"]
        record, fields = value["Aggregate"]
        enum, tag, update = record["Adt"]
        field, = fields
        variant = types[enum["id"]]["kind"]["Enum"][tag]
        require(target["src"] == "AdtConstructor" and done == "Return" and slot["kind"] == {"Local": 0}
                and slot["ty"] == result and enum == adt(result) and update is None and
                variant["name"] == name(target).split("::")[-1] and field["Move"]["kind"] == {"Local": 1}
                and field["Move"]["ty"] == error, "error constructor")
    else:
        value, _ = params["types"]
        actual, = source["generics"]["types"]
        require(path == "core::option::is_some_and" and name(types[source["id"]]) == "core::option::Option"
                and result == dest == {"Untagged": {"Scalar": "Bool"}} and singleton(args) == value and
                shared(value) == shared(actual) == shared(arg["Move"]["ty"]) ==
                shared(singleton(signature["inputs"][1])) == shared(payload) and
                name(types[adt(shared(value))["id"]]) == "feelite::evaluation_context::CancellationSignal",
                "signal projection")
    return adapter, impl, body, index, stmt, op, const


def unit_call(c, callers, path, target, unit, fresh):
    fid = target["def_id"]
    sites = [unit_site(c, f, path, target) for f in callers]
    adapter, impl = sites[0][:2]
    require(all(a is adapter and i is impl for a, i, *_ in sites), "shared function instance")
    for obj, count_types, count_items in ([(f, 4, 1) for f in callers] + [(adapter, 4, 0), (impl, 2, 0)]):
        refs = [v for v in nodes(obj) if "FnDef" in v and item_target(v) == fid]
        require(len(refs) == count_types + count_items and
                sum("skip_binder" in v["FnDef"] for v in refs) == count_types, "function item uses")
        for ref in refs:
            value = unit["ty"]["Untagged"] if "skip_binder" in ref["FnDef"] else unit["kind"]
            ref.clear()
            ref.update(deepcopy(value))
    for _, _, body, index, stmt, op, const in sites:
        require(const == unit, "unit item")
        materialize(body, index, stmt, op, unit, fresh)


def materialize(body, index, stmt, op, unit, fresh):
    statements = body["body"]["statements"]
    locals_ = body["locals"]["locals"]
    pos = len(locals_)
    locals_.append(dict(locals_[0], index=pos, ty=unit["ty"], span=stmt["span"]))
    slot = {"kind": {"Local": pos}, "ty": unit["ty"]}
    init = {"Aggregate": [{"Adt": [adt(unit["ty"]), None, None]}, []]}
    op["call"]["args"][1] = {"Move": slot}

    def extra(kind):
        return dict(stmt, id=next(fresh), kind=kind)
    statements[index:index + 1] = [extra({"StorageLive": pos}), extra({"Assign": [slot, init]}),
                                  stmt, extra({"StorageDead": pos})]


def shared_projection(c, f):
    types = c["type_decls"]
    signature = f["signature"]
    capture, args = signature["inputs"]
    source = singleton(args)
    result = signature["output"]
    value = shared(source)
    target = shared(result)
    require(types[adt(capture)["id"]]["kind"] == {"Struct": []} and
            signature["abi"] == "RustCall" and not f["generics"]["outlives"], "capturing projection")
    init, *steps, end = events(f)
    dst, init = init["Assign"]
    data, retag = init["Use"]
    forwarded(data)
    require(end == "Return" and retag == "No" and shared(dst["ty"]) == value and
            shared(data["Move"]["ty"]) == value, "projection entry")

    def borrow(op, place, field=None, slice_=False):
        ref, rhs = op["Assign"]
        access = rhs["Ref"]
        inner = access["place"]
        require(access["kind"] == "Shared" and shared(ref["ty"]) == inner["ty"], "projection borrow")
        if field is not None:
            base, key = inner["kind"]["Projection"]
            tag, index = key["Field"]
            fields = types[adt(base["ty"])["id"]]["kind"]["Struct"]
            require(tag is None and fields[index]["name"] == field and fields[index]["ty"] == inner["ty"],
                    "projection field")
            inner = base
        root, deref = inner["kind"]["Projection"]
        require(deref == "Deref" and root == place and shared(root["ty"]) == inner["ty"], "projection origin")
        metadata = access["ptr_metadata"]
        if slice_:
            local, item = metadata["Read"]["kind"]["Projection"]
            require(local == root and item == "PtrMetadata", "slice metadata")
        else:
            require(metadata["Const"]["Untagged"]["kind"] == {"Adt": [None, []]}, "thin projection")
        return ref

    parent = name(types[adt(value)["id"]])
    if parent == "feelite::environment::PreparedInput":
        last, = steps
        ref = borrow(last, dst, "backing")
    else:
        if parent == "feelite::environment::Environment":
            field, *steps = steps
            dst = borrow(field, dst, "callbacks")
        else:
            require(parent == "alloc::rcs::arc::Arc", "projection receiver")
        argument, call, last = steps
        arg = borrow(argument, dst)
        call = call["Call"]
        ptr = call["call"]["func"]["Regular"]
        arc = adt(shared(arg["ty"]))
        element, = arc["generics"]["types"]
        dest = call["dest"]
        method = c["fun_decls"][ptr["kind"]["Fun"]]
        require(name(method) == "alloc::rcs::arc::deref", "Arc projection")
        receiver, = method["signature"]["inputs"]
        output = method["signature"]["output"]
        generic, = adt(shared(receiver))["generics"]["types"]
        actual, allocator = ptr["generics"]["types"]
        require(name(types[arc["id"]]) == "alloc::rcs::arc::Arc" and
                adt(shared(receiver))["id"] == arc["id"] and
                receiver["Untagged"]["Ref"][0] == output["Untagged"]["Ref"][0] and
                generic == shared(output) == {"Untagged": {"TypeVar": {"Free": 0}}} and
                actual == element and name(types[adt(allocator)["id"]]) == "alloc::alloc::Global" and
                call["call"]["args"] == [{"Move": arg}] and shared(dest["ty"]) == element, "Arc projection")
        if parent == "feelite::environment::Environment":
            ref = borrow(last, dest, slice_=True)
        else:
            ref = borrow(last, dest, "slots")
    require(ref["kind"] == {"Local": 0} and shared(ref["ty"]) == target and
            "Ref" not in target["Untagged"], "projection return")
    incoming = source["Untagged"]["Ref"][0]
    outgoing = result["Untagged"]["Ref"][0]
    regions = adt(capture)["generics"]["regions"]
    params = f["generics"]["regions"]
    require(regions == [{"Var": {"Free": p["index"]}} for p in params] and
            regions[-2:] == [incoming, outgoing] and incoming != outgoing and
            all(p["variance"] == p["mutability"] == "Unknown" and not p["late_bound"]
                for p in params[-2:]), "shared lifetimes")
    result["Untagged"]["Ref"][0] = deepcopy(incoming)
    return parent


def host_projections(c):
    paths = [shared_projection(c, f) for f in c["fun_decls"]
             if f and name(f) == "feelite::eval::evaluate_host_aware::call_once"
             and "Ref" in f["signature"]["output"]["Untagged"]]
    require(sorted(paths) == ["alloc::rcs::arc::Arc", "feelite::environment::Environment"],
            "host-aware reference closures")


def prepare(c):
    functions, types = c["fun_decls"], c["type_decls"]

    def function(path):
        f, = (f for f in functions if f and name(f) == "feelite::" + path)
        return f

    runtime, = (t for t in types if t and name(t) == "feelite::outcome::RuntimeFailure")
    host, = (v for v in runtime["kind"]["Enum"] if v["name"] == "HostError")
    error, = host["fields"]
    box = adt(error["ty"])
    require(name(types[box["id"]]) == "alloc::boxed::Box", "host error box")
    inner, = box["generics"]["types"]
    binder = inner["Untagged"]["DynTrait"]["binder"]
    params = binder["params"]
    bounds = params["trait_clauses"]
    traits = [b["trait_"]["skip_binder"] for b in bounds]
    bound = {"Untagged": {"TypeVar": {"Bound": [1, 0]}}}
    require(binder["kind"] == "Dyn" and
            sorted(name(c["trait_decls"][t["id"]]) for t in traits) ==
            ["core::error::Error", "core::marker::Send", "core::marker::Sync"] and
            all(t["generics"]["types"] == [bound] for t in traits) and
            [r["skip_binder"] for r in params["outlives"]] == [[{"Llo": bound}, "Static"]],
            "dynamic host bounds")
    payload = deepcopy(runtime)
    payload.update(def_id=len(types), kind="Opaque", layout=[], monomorphic_layouts=[])
    payload["item_meta"]["name"][-1] = {"Ident": ["HostErrorPayload", 0]}
    types.append(payload)
    constructor = "outcome::ValueEvaluationError::"
    error["ty"] = deepcopy(function(constructor + "Runtime")["signature"]["inputs"][0])
    require(adt(error["ty"])["id"] == runtime["def_id"], "runtime constructor")
    adt(error["ty"])["id"] = payload["def_id"]
    order = c["ordered_decls"]
    order.insert(order.index({"Type": {"NonRec": runtime["def_id"]}}), {"Type": {"NonRec": payload["def_id"]}})

    unit = next(t["Const"]["Untagged"] for t in nodes(functions) if isinstance(t.get("Const"), dict)
                and "Untagged" in t["Const"] and t["Const"]["Untagged"]["kind"] == {"Adt": [None, []]}
                and t["Const"]["Untagged"]["ty"]["Untagged"].get("Adt", {}).get("builtin") == "Tuple")
    require(not adt(unit["ty"])["generics"]["types"], "unit type")
    fresh = count(1 + max(s["id"] for s in nodes(functions)
                          if "id" in s and "span" in s and isinstance(s["id"], int)))
    evaluate = [function("program::evaluate_value"), function("program::evaluate_prepared_value")]
    for variant in ("Runtime", "Diagnostic"):
        unit_call(c, evaluate, "core::result::map_err", function(constructor + variant), unit, fresh)
    cancellation = {}
    for f in functions:
        if f and name(f) == "feelite::evaluation_context::is_cancelled":
            ref, = f["signature"]["inputs"]
            receiver = types[adt(ref["Untagged"]["Ref"][1])["id"]]
            cancellation[name(receiver)] = f
    context = "feelite::evaluation_context::EvaluationContext"
    signal = "feelite::evaluation_context::CancellationSignal"
    require(cancellation.keys() == {context, signal}, "cancellation declarations")
    cancellation[signal]["body"] = "Opaque"
    cancellation[signal]["item_meta"]["opacity"] = "Opaque"
    unit_call(c, [cancellation[context]], "core::option::is_some_and",
              cancellation[signal], unit, fresh)
    paths = [shared_projection(c, f) for f in functions if f and name(f) == "feelite::program::run::call_once"
        and "Ref" in f["signature"]["output"]["Untagged"]]
    require(sorted(paths) == ["feelite::environment::PreparedInput"], "reference closures")


if __name__ == "__main__":
    handler = host_projections if sys.argv[1] == "--host-projections" else prepare
    source, output = map(Path, sys.argv[2:] if handler is host_projections else sys.argv[1:])
    data = json.loads(source.read_bytes())
    require(not data["has_errors"], "Charon errors")
    handler(data["translated"])
    output.write_text(json.dumps(data))
