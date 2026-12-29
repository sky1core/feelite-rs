# SPDX-License-Identifier: Apache-2.0
from copy import deepcopy
from itertools import count
import json
import re
from pathlib import Path
import sys

from syntax_llbc import declared, function_items, materialize_unit


def require(test, label):
    if not test:
        raise ValueError("Unexpected numeric evaluation " + label)


def name(item):
    return "::".join(p["Ident"][0] for p in item["item_meta"]["name"] if "Ident" in p)


def nodes(value):
    if isinstance(value, dict):
        yield value
        for x in value.values():
            yield from nodes(x)
    elif isinstance(value, list):
        for x in value:
            yield from nodes(x)


def statements(f):
    return f["body"]["Structured"]["body"]["statements"]


def events(f):
    return [s["kind"] for s in statements(f)
            if not isinstance(s["kind"], dict) or not {"StorageLive", "StorageDead"}.intersection(s["kind"])]


def restrict(switch, ty, required):
    data = switch["data"]
    cases = ty["kind"]["Enum"]
    blocks = switch["branches"]
    require(data["fallback"] is None and len(cases) == len(blocks), name(ty) + " coverage")
    selected = {}
    seen = set()
    for term, pos in data["branches"]:
        decl, tag = term["Untagged"]["kind"]["Discriminant"]
        require(decl["id"] == ty["def_id"] and 0 <= tag < len(cases) and cases[tag]["id"] == tag,
                name(ty) + " discriminant")
        require(tag not in seen and 0 <= pos < len(blocks), name(ty) + " target")
        seen.add(tag)
        label = cases[tag]["name"]
        block = blocks[pos]["statements"]
        if label in required:
            selected[label] = block
        else:
            block[:] = [dict(block[0], kind="UndefinedBehavior")]
    require(len(seen) == len(cases) and {pos for _, pos in data["branches"]} == set(range(len(blocks)))
            and set(selected) == set(required), name(ty) + " distinct cases")
    return selected


def adt(ty):
    return ty["Untagged"]["Adt"]


def restore_borrow(c, mir):
    map_type = re.escape("std::collections::HashMap<usize, value::Value, "
                         "std::hash::BuildHasherDefault<slot_map::SlotHasher>>")
    signature, = re.findall(
        r"^fn eval::eval_host::\{closure#0\}\(.*"
        rf"fn\(\(&'\?(\d+) {map_type},\)\) "
        r"-> std::option::Option<&'\?(\d+) value::Value> upvar_tys=\(&'\?\d+ usize,\)\}, "
        rf"_2: &'\?(\d+) {map_type}\) "
        r"-> std::option::Option<&'\?(\d+) value::Value> \{$", mir, re.M)
    table, output, arg, ret = signature
    edges = set(re.findall(r"^\| '\?(\d+): '\?(\d+) due to BoringNoLocation at All\(", mir, re.M))
    (parent, child), = re.findall(r"^\| where '\?(\d+): '\?(\d+)$", mir, re.M)
    constraints = mir.split("| Free Region Constraints\n")
    require(len(constraints) == 2 and constraints[1].startswith(f"| where '?{parent}: '?{child}\n|\nfn "),
            "host lookup free regions")
    for a, b in ((parent, table), (parent, arg), (child, output), (child, ret)):
        require((a, b) in edges and (b, a) in edges, "host lookup signature lifetime")
    path = [{"Ident": [part, 0]} for part in ("feelite", "eval", "eval_host")]
    read, = (decl for decl in c["fun_decls"] if decl and name(decl) == "feelite::eval::eval_host::call_once"
             and c["type_decls"][adt(decl["signature"]["inputs"][0])["id"]]["item_meta"]["name"] ==
             path + [{"Builtin": ["Closure", 0]}])
    closure, args = map(adt, read["signature"]["inputs"])
    option = adt(read["signature"]["output"])
    require(args["builtin"] == "Tuple" and name(c["type_decls"][option["id"]]) == "core::option::Option" and
            not read["generics"]["outlives"] and read["signature"]["abi"] == "RustCall", "host lookup closure")

    def borrowed(wrapper):
        item, = wrapper["generics"]["types"]
        region, ty, kind = item["Untagged"]["Ref"]
        require(kind == "Shared", "host lookup shared reference")
        return region, adt(ty)

    source, slots = borrowed(args)
    target, value = borrowed(option)
    key, element, state, allocator = slots["generics"]["types"]
    require(name(c["type_decls"][slots["id"]]) == "std::collections::hash::map::HashMap" and
            name(c["type_decls"][value["id"]]) == "feelite::value::Value" and adt(element) == value and
            [source, target] == [{"Var": {"Free": 3}}, {"Var": {"Free": 4}}] and
            closure["generics"]["regions"][3:5] == [source, target], "host lookup argument and result")
    read["generics"]["outlives"].append({"regions": [], "outlives": [], "skip_binder": [source, target]})


def prepare_host(c, mir):
    restore_borrow(c, mir)
    error, = (f for f in c["fun_decls"] if f and name(f) == "core::option::ok_or_else")
    seq = statements(error)
    i, = (index for index, s in enumerate(seq) if "Call" in s["kind"])
    stmt = seq[i]
    call = stmt["kind"]["Call"]["call"]
    trait, method = call["func"]["Regular"]["kind"]["Trait"]
    decl = trait["Untagged"]["trait_decl_ref"]
    fn, arg, result = decl["generics"]["types"]
    closure, const = call["args"]
    unit = const["Const"]["Untagged"]
    require(name(c["trait_decls"][decl["id"]]) == "core::ops::function::FnOnce" and method == 0 and
            arg == unit["ty"] and unit["kind"] == {"Adt": [None, []]} and adt(arg)["builtin"] == "Tuple"
            and not adt(arg)["generics"]["types"] and closure["Move"]["ty"] == fn and
            stmt["kind"]["Call"]["dest"]["ty"] == result, "missing-name unit argument")
    fresh = count(1 + max(s["id"] for s in nodes(c["fun_decls"])
                          if "id" in s and "span" in s and isinstance(s["id"], int)))
    materialize_unit(error, seq, unit, i, stmt, call, fresh)


def prepare_index(c, mir, fresh):
    prefix = "feelite::eval::source_eval::finish_filter_index"
    (result, captured, returned), = re.findall(
        r"^fn eval::source_eval::finish_filter_index::\{closure#2\}\(_1: .*"
        r"fn\(\(usize,\)\) -> std::option::Option<&'\?(\d+) value::Value> "
        r"upvar_tys=\(&'\?(\d+) value::Collection<value::Value>,\)\}, _2: usize\) "
        r"-> std::option::Option<&'\?(\d+) value::Value> \{$", mir, re.M)
    edges = set(re.findall(r"^\| '\?(\d+): '\?(\d+) due to BoringNoLocation at All\(", mir, re.M))
    (parent, child), = re.findall(r"^\| where '\?(\d+): '\?(\d+)$", mir, re.M)
    for a, b in ((parent, captured), (child, result), (child, returned)):
        require((a, b) in edges and (b, a) in edges, "index capture lifetime")
    funcs = c["fun_decls"]
    caller, = (f for f in funcs if f and name(f) == prefix)
    selector = caller["signature"]["inputs"][0]["Untagged"]
    selector_ty = caller["signature"]["inputs"][0] if "Adt" in selector else selector["Ref"][1]
    selector_name = name(c["type_decls"][adt(selector_ty)["id"]])
    require(selector_name in ("feelite::diagnostic::Span", "feelite::syntax::ast::Expr"),
            "index diagnostic input")
    target_slot = 2 if selector_name == "feelite::diagnostic::Span" else 3
    read, = (f for f in funcs if f and name(f) == prefix + "::call_once"
             and c["type_decls"][adt(f["signature"]["inputs"][0])["id"]]["item_meta"]["name"][-1]
             == {"Builtin": ["Closure", 2]})
    closure, args = map(adt, read["signature"]["inputs"])
    field, = c["type_decls"][closure["id"]]["kind"]["Struct"]
    option = adt(read["signature"]["output"])
    source, items, ref = field["ty"]["Untagged"]["Ref"]
    target, value, kind = option["generics"]["types"][0]["Untagged"]["Ref"]
    require(not read["generics"]["outlives"] and read["signature"]["abi"] == "RustCall"
            and name(c["type_decls"][option["id"]]) == "core::option::Option" and ref == kind == "Shared"
            and name(c["type_decls"][adt(items)["id"]]) == "feelite::value::Collection"
            and adt(items)["generics"]["types"] == [value]
            and name(c["type_decls"][adt(value)["id"]]) == "feelite::value::Value"
            and closure["generics"]["regions"][target_slot:] == [target, source]
            and [target, source] == [{"Var": {"Free": target_slot}}, {"Var": {"Free": target_slot + 1}}],
            "index capture")
    read["generics"]["outlives"].append({"regions": [], "outlives": [], "skip_binder": [source, target]})
    adapter, = (f for f in funcs if f and name(f) == "feelite::value::call_once")
    implementation = c["trait_impls"][adapter["src"]["TraitImpl"]["impl_ref"]["id"]]
    call, end = events(adapter)
    clone = funcs[call["Call"]["call"]["func"]["Regular"]["kind"]["Fun"]]
    require(name(clone) == "feelite::value::clone" and clone["signature"]["output"] == value,
            "clone of the indexed element")
    function_items(c, [(caller, {clone["def_id"]: 2})], fresh, map_or=clone["def_id"],
                   scope=([caller, adapter], [implementation]))


def prepare_collection_layout(c, fresh):
    size, = (f for f in c["fun_decls"] if f and name(f) == "feelite::value::push_checked")
    strlen, = (f for f in c["fun_decls"] if f and name(f) == "core::str::len")
    adapter, = (f for f in c["fun_decls"] if f and name(f) == "core::str::call_once")
    impl = c["trait_impls"][adapter["src"]["TraitImpl"]["impl_ref"]["id"]]
    function_items(c, [(size, {strlen["def_id"]: 1})], fresh, map_or=strlen["def_id"], scope=([size, adapter], [impl]))


def prepare_arguments(c, collection):
    functions = c["fun_decls"]
    base = "feelite::eval::builtin_binding::"
    trait = "core::iter::traits::iterator::Iterator"

    def function(path):
        result, = (f for f in functions if f and name(f) == path)
        return result

    def kind(path):
        item, = (t for t in c["type_decls"] if t and name(t) == path)
        return item

    iterator, = (t for t in c["trait_decls"] if t and name(t) == trait)
    def direct_method(method, expected):
        copied = function(trait + "::" + method)
        default = copied["src"]["TraitDefault"]
        idx = default["item_id"]
        require(default["trait_ref"]["id"] == iterator["def_id"]
                and iterator["methods"][idx]["skip_binder"]["name"] == method, "Iterator::" + method)
        direct = []
        for f in functions:
            if not f:
                continue
            for node in nodes(f["body"]):
                if isinstance(node.get("Trait"), list):
                    ref, slot = node["Trait"]
                    require(slot != idx or ref["Untagged"]["trait_decl_ref"]["id"] != iterator["def_id"],
                            "indirect copied call")
                if node.get("Fun") == copied["def_id"]:
                    direct.append(name(f))
        require(sorted(direct) == [base + f for f in expected], "direct " + method + " calls")
        for item in [iterator] + [impl for impl in c["trait_impls"] if impl]:
            if idx >= len(item["methods"]):
                continue
            method = item["methods"][idx]
            if method and method["kind"] == {"TraitMethod": [iterator["def_id"], idx]}:
                require(item is iterator or method["skip_binder"]["id"] == copied["def_id"], "copied implementation")
                item["methods"][idx] = None
        require(iterator["methods"][idx] is None, "copied slot")

    if collection:
        direct_method("copied", ["check_collection_arguments", "check_collection_arguments", "match_candidates"])
        direct_method("flat_map", ["check_collection_arguments"])
    else:
        direct_method("copied", ["check_numeric_arguments", "match_candidates"])

    def select(f, ty, labels):
        switch, = (node["Switch"] for node in nodes(f["body"]) if "Switch" in node and
                   node["Switch"]["data"]["scrutinee"].get("Discriminant", {}).get("kind") == {"Local": 2})
        restrict(switch, ty, labels)

    conforms = function(base + "conforms")
    if collection:
        signatures = declared(c, "fun_decls", "syntax::forms::collection_forms")
        by_kind, = (s["kind"]["Switch"] for s in statements(signatures) if "Switch" in s["kind"])
        require(by_kind["data"]["scrutinee"]["Discriminant"]["kind"] == {"Local": 1}, "collection forms")
        restrict(by_kind, kind("feelite::syntax::names::CollectionBuiltin"), {"List"})
        check = function(base + "check_collection_arguments")
        outer = statements(check)[17]["kind"]["Switch"]
        require(outer["data"]["scrutinee"]["Discriminant"]["kind"] == {"Local": 6}, "collection contract")
        forms = restrict(outer, kind(base + "CollectionContract"), {"Forms"})["Forms"]
        choice, = (n["Switch"] for n in nodes(forms) if "Switch" in n)
        owner, field = choice["data"]["scrutinee"]["Discriminant"]["kind"]["Projection"]
        require(owner["kind"] == {"Local": 4} and field == {"Field": [None, 2]}, "form field")
        restrict(choice, kind("core::option::Option"), {"None"})
    else:
        select(conforms, kind("feelite::syntax::forms::Formal"), {"Number", "String", "Any", "Context"})
    end = statements(function(base + "check_match"))
    branch = end[1]["kind"]["Switch"]
    require(branch["data"]["scrutinee"]["Discriminant"]["kind"] == {"Local": 3}
            and end[-1]["kind"] == "Return", "argument match result")
    fallthrough, = (b["statements"] for b in branch["branches"] if not b["statements"])
    require(all(not b["statements"] or b["statements"][-1]["kind"] == "Return"
                for b in branch["branches"]), "argument match returns")
    fallthrough[:] = end[2:]
    del end[2:]
    restrict(branch, kind(base + "ArgumentMatch"), {"Accepted"})

    matcher = function(base + "match_candidates")
    main = statements(matcher)
    outer, inner = (node["Loop"] for node in nodes(matcher["body"]) if "Loop" in node)
    require(main[20]["kind"]["Loop"] is outer, "signature loop")
    block, = (b["statements"] for b in nodes(outer) if "statements" in b and
              any(isinstance(s["kind"], dict) and s["kind"].get("Loop") is inner for s in b["statements"]))
    require(block[26]["kind"]["Loop"] is inner and block[-1]["kind"] == {"Continue": 0},
            "formal loop and next signature")
    body = inner["statements"]
    require(len(body) == 19 and body[5]["kind"]["Call"]["call"]["func"]["Regular"]["kind"] ==
            {"Fun": function("core::iter::adapters::zip::next")["def_id"]}, "zip next")
    for seq in (outer["statements"], body):
        test = seq[7]["kind"]["Switch"]
        require(test["data"]["scrutinee"]["Discriminant"] == seq[5]["kind"]["Call"]["dest"],
                "iterator result")
        cases = restrict(test, kind("core::option::Option"), {"None", "Some"})
        require(cases["None"] is test["branches"][0]["statements"] and not cases["Some"]
                and len(cases["None"]) == 1 and cases["None"][0]["kind"] == {"Break": 0},
                "iterator termination")
    check = body[17]["kind"]["Call"]
    condition = body[18]["kind"]["Switch"]
    tag, = condition["data"]["branches"]
    require(check["call"]["func"]["Regular"]["kind"] == {"Fun": conforms["def_id"]}
            and condition["data"]["scrutinee"] == {"Value": {"Move": check["dest"]}}
            and condition["data"]["fallback"] == 0 and tag[1] == 1
            and tag[0]["Untagged"]["kind"] == {"Bool": False} and len(condition["branches"]) == 2,
            "formal comparison")
    yes, no = (b["statements"] for b in condition["branches"])
    require(yes[-1]["kind"] == {"Continue": 0} and sum(n.get("Continue") == 1 for n in nodes(no)) == 1,
            "direct match or conversion")
    no[:] = [dict(no[0], kind="UndefinedBehavior")]

    def unfold(remaining):
        seq = deepcopy(body)
        none, some = (b["statements"] for b in seq[7]["kind"]["Switch"]["branches"])
        if remaining:
            seq[-1]["kind"]["Switch"]["branches"][0]["statements"][-1:] = unfold(remaining - 1)
            some[:] = seq[8:]
        else:
            some.append(dict(none[0], kind="UndefinedBehavior"))
        none[:] = deepcopy(block[27:])
        return seq[:8]

    def numbered(value):
        return (n for n in nodes(value) if "statements" in n or "comments_before" in n)

    fresh = count(1 + max(n["id"] for n in numbered(matcher["body"])))
    selected = unfold(1 if collection else 2)
    for node in numbered(selected):
        node["id"] = next(fresh)
    block[26:] = selected
    signatures = outer["statements"]
    lengths = []
    for index, source in ((14, 11), (19, 1)):
        place, borrow = signatures[index - 1]["kind"]["Assign"]
        access, deref = borrow["Ref"]["place"]["kind"]["Projection"]
        call = signatures[index]["kind"]["Call"]
        require(borrow["Ref"]["kind"] == "Shared" and deref == "Deref"
                and access["kind"] == {"Local": source}
                and call["call"]["func"]["Regular"]["kind"] == {"Fun": function("core::slice::len")["def_id"]}
                and call["call"]["args"] == [{"Move": place}], "signature and actual lengths")
        lengths.append({"Move": call["dest"]})
    test, expr = signatures[21]["kind"]["Assign"]
    choose = signatures[22]["kind"]["Switch"]
    mismatch, matched = (b["statements"] for b in choose["branches"])
    choice, = choose["data"]["branches"]
    require(expr["BinaryOp"] == ["Ne", *lengths] and choose["data"]["scrutinee"] == {"Value": {"Move": test}}
            and choose["data"]["fallback"] == 0 and choice[1] == 1
            and choice[0]["Untagged"]["kind"] == {"Bool": False}
            and matched is block
            and all("StorageDead" in s["kind"] for s in mismatch + signatures[23:-1])
            and signatures[-1]["kind"] == {"Continue": 0}, "signature length mismatch")
    for node in nodes(outer):
        if node.get("kind") in ({"Break": 0}, {"Continue": 0}):
            node["kind"] = "UndefinedBehavior"
    another = deepcopy(signatures[23:-1] + signatures)
    for node in numbered(another):
        node["id"] = next(fresh)
    if not collection:
        mismatch.extend(another)
    main[20:21] = signatures
    require(not any({"Break", "Continue", "Loop"}.intersection(n) for n in nodes(matcher["body"])),
            "selected numeric argument path")


if __name__ == "__main__":
    data = json.loads(Path(sys.argv[1]).read_bytes())
    require(not data["has_errors"], "Charon errors")
    if Path(sys.argv[1]).name == "HostProbe.llbc":
        mir, = (Path(sys.argv[1]).parent / "mir").glob("feelite.eval-eval_host-{closure#0}.*.nll.*.mir")
        prepare_host(data["translated"], mir.read_text())
    elif Path(sys.argv[1]).name in {"ScalarBinding.llbc", "CountBinding.llbc"}:
        prepare_arguments(data["translated"], Path(sys.argv[1]).name == "CountBinding.llbc")
    elif Path(sys.argv[1]).name == "CollectionIndexCallees.llbc":
        crate = data["translated"]
        fresh = count(1 + max(node["id"] for node in nodes(crate["fun_decls"])
                              if {"id", "kind", "span"} <= node.keys()))
        prepare_collection_layout(crate, fresh)
    else:
        raise ValueError("Unexpected expression preparation input " + Path(sys.argv[1]).name)
    Path(sys.argv[2]).write_text(json.dumps(data))
