# SPDX-License-Identifier: Apache-2.0
from collections import Counter
from copy import deepcopy
from itertools import count


def require(condition, what):
    if not condition:
        raise ValueError("Unexpected syntax " + what)


def name(item):
    return "::".join(x["Ident"][0] for x in item["item_meta"]["name"] if "Ident" in x)


def nodes(value):
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from nodes(child)
    if isinstance(value, list):
        for child in value:
            yield from nodes(child)


def declared(c, key, path):
    item, = (item for item in c[key] if item and name(item) == "feelite::" + path and
             item["item_meta"]["name"][-1] == {"Ident": [path.split("::")[-1], 0]})
    require(c[key][item["def_id"]] is item, path)
    return item


def statements(f):
    return f["body"]["Structured"]["body"]["statements"]


def call(c, stmt, path):
    step = stmt["kind"]["Call"]
    ref = step["call"]["func"]["Regular"]
    f = c["fun_decls"][ref["kind"]["Fun"]]
    require(name(f) == path, path)
    return step, ref, f


def scalar(ty, kind):
    return {"Untagged": {"ty": {"Untagged": {"Scalar": ty}}, "kind": kind}}


def reject(seq):
    require(seq, "nonempty excluded path")
    seq[:] = [dict(seq[0], kind="UndefinedBehavior")]


def sequence(block):
    return block["statements"]


def local(place):
    key, = place["kind"]
    require(key == "Local", "local place")
    return place["kind"][key]


def projection(place, expected):
    base, field = place["kind"]["Projection"]
    require(field == expected, "field projection")
    return base


def copied(stmt):
    dest, use = stmt["kind"]["Assign"]
    src, mode = use["Use"]
    require(mode == "Yes", "copy mode")
    return dest, src["Copy"][0]


def moved(stmt, target, source):
    dest, use = stmt["kind"]["Assign"]
    value, mode = use["Use"]
    require(local(dest) == target and mode == "Yes" and local(value["Move"]) == source, "move")


def ref_to(stmt, mode):
    dest, expr = stmt["kind"]["Assign"]
    ref = expr["Ref"]
    require(ref["kind"] == mode, mode + " borrow")
    return dest, ref["place"]


def invoke(c, stmt, path, result, args):
    step, _, _ = call(c, stmt, path)
    require(local(step["dest"]) == result and
            [local(arg["Move"]) for arg in step["call"]["args"]] == args, path + " arguments")
    return step["dest"]


def boolean_test(stmt, operand):
    switch = stmt["kind"]["Switch"]
    require(switch["data"] == {"scrutinee": {"Value": {"Move": operand}},
            "branches": [[scalar("Bool", {"Bool": False}), 1]], "fallback": 0}, "boolean switch")
    left, right = switch["branches"]
    return sequence(left), sequence(right)


def variants(c, decision, path):
    scrutinee = decision["scrutinee"]["Discriminant"]
    ty = scrutinee["ty"]["Untagged"]["Adt"]
    enum = c["type_decls"][ty["id"]]
    require(name(enum) == path, path)
    return scrutinee, ty, [row["name"] for row in enum["kind"]["Enum"]]


def fresh_ids(c):
    return count(1 + max(x["id"] for x in nodes(c["fun_decls"]) if
                         "span" in x and isinstance(x.get("id"), int)))


def clone(seq, ids):
    result = deepcopy(seq)
    for row in nodes(result):
        if "span" in row and isinstance(row.get("id"), int):
            row["id"] = next(ids)
    return result


def materialize_unit(parent, branch, unit, index, stmt, call, fresh, position=1):
    locals_ = parent["body"]["Structured"]["locals"]["locals"]
    slot = len(locals_)
    locals_.append(dict(locals_[0], index=slot, ty=unit["ty"], span=stmt["span"]))
    place = {"kind": {"Local": slot}, "ty": unit["ty"]}
    call["args"][position] = {"Move": place}
    init = {"Aggregate": [{"Adt": [unit["ty"]["Untagged"]["Adt"], None, None]}, []]}

    def extra(kind):
        return dict(stmt, id=next(fresh), kind=kind)
    branch[index:index + 1] = [extra({"StorageLive": slot}), extra({"Assign": [place, init]}),
                               stmt, extra({"StorageDead": slot})]


def number_items(c, evaluate, ids, *, maps, references=None):
    functions = c["fun_decls"]
    make, = (f for f in functions if f and name(f) == "feelite::value::Value::Number")
    if make["src"] != "AdtConstructor":
        raise ValueError("Unexpected numeric function items")
    ctor = make["def_id"]
    reader = length = converter = None
    callers = [(evaluate, {ctor: maps})]
    if references is not None:
        read, = (f for f in functions if f and name(f) == "feelite::value::as_number")
        require("Structured" in read["body"], "number projection")
        reader = read["def_id"]
        push, = (f for f in functions if f and name(f) == "feelite::value::push")
        strlen, = (f for f in functions if f and name(f) == "core::str::len")
        length = strlen["def_id"]
        callers.append((push, {length: 1}))
        callers[0][1][reader] = 4
        callers.append((references, {reader: 1}))
        extrema, = (f for f in functions if f and f["src"] == "Normal" and
                    name(f) == "feelite::eval::builtin_aggregate::number_extremum")
        callers.append((extrema, {reader: 1}))
        stddev, = (f for f in functions if f and name(f) == "feelite::eval::builtin_aggregate::stddev")
        callers.append((stddev, {ctor: 1}))
        convert, = (f for f in functions if f and name(f) == "feelite_decnum::fixed_exact::normalized::from_fixed")
        aggregate, = (f for f in functions if f and name(f) == "feelite::eval::builtin_aggregate::aggregate_sum")
        converter = convert["def_id"]
        callers.append((aggregate, {converter: 1}))

    function_items(c, callers, ids, ctor, reader=reader, map_or=length, converter=converter)


def boolean_list_length(c, caller, ids):
    functions = c["fun_decls"]
    targets = {x["FnDef"]["skip_binder"]["kind"]["Fun"]
               for x in nodes(caller["body"]) if "FnDef" in x and "skip_binder" in x["FnDef"]}
    length, = (functions[i] for i in targets if functions[i]["item_meta"]["lang_item"] == "SliceLen")
    method, = (f for f in functions if f and name(f) == "core::slice::call_once" and
               any(x.get("kind") == {"Fun": length["def_id"]} for x in nodes(f["signature"])))
    instance = c["trait_impls"][method["src"]["TraitImpl"]["impl_ref"]["id"]]
    function_items(c, [(caller, {length["def_id"]: 1})], ids, map_or=length["def_id"],
                   scope=([caller, method], [instance]))


def function_items(c, callers, ids, ctor=None, *, reader=None, map_or=None, converter=None, scope=None):
    functions = c["fun_decls"]
    selected, instances = (functions, c["trait_impls"]) if scope is None else scope
    targets = {i for i in (ctor, reader, map_or, converter) if i is not None}
    unit = next(t["Const"]["Untagged"] for t in nodes(functions) if isinstance(t.get("Const"), dict)
                and t["Const"].get("Untagged", {}).get("kind") == {"Adt": [None, []]}
                and t["Const"]["Untagged"]["ty"]["Untagged"]["Adt"]["builtin"] == "Tuple"
                and not t["Const"]["Untagged"]["ty"]["Untagged"]["Adt"]["generics"]["types"])

    def item(n):
        ref = n["FnDef"]
        value = ref.get("skip_binder", ref)
        fun = value["kind"]["Fun"]
        args = value["generics"]
        if fun == map_or and functions[fun]["item_meta"]["lang_item"] == "SliceLen":
            ty, = args["types"]
            arg = ty["Untagged"]
            if "Adt" in arg:
                adt = arg["Adt"]
                require(name(c["type_decls"][adt["id"]]) == "feelite::value::Value" and
                        not any(adt["generics"].values()), "slice length value type")
            else:
                require(arg.get("TypeVar") in ({"Free": 0}, {"Bound": [1, 0]}), "slice length element type")
        elif args["types"]:
            raise ValueError("Unexpected function item types")
        if (fun not in targets or any(args[k] for k in ("const_generics", "trait_refs"))
                or len(args["regions"]) != int(fun in (reader, map_or)) or ref.get("outlives")
                or len(ref.get("regions", [])) != int("skip_binder" in ref and fun in (reader, map_or))):
            raise ValueError("Unexpected numeric function parameters")
        return fun

    adapters = {}
    for f in selected:
        if not f or any(f is caller for caller, _ in callers) or not any("FnDef" in r for r in nodes(f)):
            continue
        invoke, end = (s["kind"] for s in f["body"]["Structured"]["body"]["statements"]
                       if "StorageLive" not in s["kind"] and "StorageDead" not in s["kind"])
        impl = c["trait_impls"][f["src"]["TraitImpl"]["impl_ref"]["id"]]
        trait = c["trait_decls"][impl["impl_trait"]["id"]]
        if name(f) == "feelite::value::as_number::clone":
            dest, source = copied({"kind": invoke})
            base, field = source["kind"]["Projection"]
            require(reader is not None and name(trait) == "core::clone::Clone" and end == "Return"
                    and local(dest) == 0 and local(base) == 1 and field == "Deref"
                    and f["signature"]["output"] == dest["ty"] == source["ty"] and not impl["is_negative"]
                    and [m["skip_binder"]["id"] for m in impl["methods"]] == [f["def_id"]]
                    and all(item(r) == reader for r in nodes([f, impl]) if "FnDef" in r),
                    "number projection clone copies the function item")
            continue
        target = invoke["Call"]["call"]["func"]["Regular"]["kind"]["Fun"]
        arg, = invoke["Call"]["call"]["args"]
        pair, field = arg["Move"]["kind"]["Projection"]
        if (target not in targets or f["signature"]["abi"] != "RustCall" or end != "Return"
                or invoke["Call"]["dest"]["kind"] != {"Local": 0} or pair["kind"] != {"Local": 2}
                or field != {"Field": [None, 0]} or impl["is_negative"]
                or [m["skip_binder"]["id"] for m in impl["methods"]] != [f["def_id"]]
                or any(item(r) != target for r in nodes([f, impl]) if "FnDef" in r)):
            raise ValueError("Unexpected numeric adapter")
        adapters[target, name(trait)] = impl["def_id"]

    once, mutable = ("core::ops::function::" + k for k in ("FnOnce", "FnMut"))
    expected_adapters = {(target, once) for target in targets}
    if reader is not None:
        expected_adapters.add((reader, mutable))
    if set(adapters) != expected_adapters:
        raise ValueError("Unexpected numeric adapter traits")
    for caller, expected_uses in callers:
        uses = Counter()
        for block in list(nodes(caller["body"]["Structured"])):
            seq = block.get("statements", [])
            for i in range(len(seq) - 1, -1, -1):
                stmt = seq[i]
                if "Call" not in stmt["kind"]:
                    continue
                call = stmt["kind"]["Call"]["call"]
                position = 2 if map_or in expected_uses else 1
                if len(call["args"]) != position + 1:
                    continue
                fn = call["args"][position].get("Const", {}).get("Untagged")
                if not fn or "FnDef" not in fn["kind"]:
                    continue
                target = item(fn["kind"])
                method = call["func"]["Regular"]
                method_name = name(functions[method["kind"]["Fun"]])
                if target == map_or:
                    expected, action, index = "core::option::map_or", once, 0
                elif target == reader:
                    expected, action, index = "core::iter::traits::iterator::Iterator::filter_map", mutable, 1
                else:
                    expected, action, index = "core::result::map", once, 0
                instance = method["generics"]["trait_refs"][index]["skip_binder"]["Untagged"]["kind"]["TraitImpl"]
                if (method_name != expected or instance["id"] != adapters[target, action]
                        or item(fn["ty"]["Untagged"]) != target):
                    raise ValueError("Unexpected numeric function argument")
                materialize_unit(caller, seq, unit, i, stmt, call, ids, position)
                uses[target] += 1
        if uses != expected_uses:
            raise ValueError((name(caller), uses, expected_uses))
    for table in (selected, instances):
        for ref in nodes(table):
            if "FnDef" in ref:
                item(ref)
                if "skip_binder" not in ref["FnDef"]:
                    raise ValueError("Unexpected remaining aggregate item value")
                ref.clear()
                ref.update(deepcopy(unit["ty"]["Untagged"]))
