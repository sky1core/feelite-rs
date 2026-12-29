# SPDX-License-Identifier: Apache-2.0
from copy import deepcopy
from itertools import count
import json
from pathlib import Path
import sys

from syntax_llbc import (
    boolean_test, call, clone, copied, declared, fresh_ids, invoke, local, moved, name, nodes,
    projection, ref_to, reject, require, scalar, sequence, statements, variants,
)


def select(c, switch, path, variant):
    data = switch["data"]
    adt = data["scrutinee"]["Discriminant"]["ty"]["Untagged"]["Adt"]
    enum = c["type_decls"][adt["id"]]
    require(name(enum) == "feelite::" + path, path)
    tags = [row["name"] for row in enum["kind"]["Enum"]]
    index = tags.index(variant)
    branches = switch["branches"]
    targets = {}
    for key, dest in data["branches"]:
        ty, tag = key["Untagged"]["kind"]["Discriminant"]
        require(ty == adt and 0 <= tag < len(tags) and tag not in targets, "switch tag")
        require(0 <= dest < len(branches), "switch destination")
        targets[tag] = dest
    fallback = data["fallback"]
    if fallback is None:
        require(len(targets) == len(tags), "incomplete switch")
    else:
        require(0 <= fallback < len(branches) and fallback not in targets.values(), "fallback arm")
    keep = targets[index]
    require(list(targets.values()).count(keep) == 1 and keep != data["fallback"], variant + " arm")
    for i, block in enumerate(branches):
        if i != keep:
            first = block["statements"][0]
            block["statements"] = [dict(first, kind="UndefinedBehavior")]


def number(c):
    atom = declared(c, "fun_decls", "syntax::parser::atom")
    seq = statements(atom)
    i, = (i for i, s in enumerate(seq) if "Switch" in s["kind"])
    switch = seq[i]["kind"]["Switch"]
    j, = (j for j, s in enumerate(seq[:i]) if "Call" in s["kind"])
    call = seq[j]["kind"]["Call"]
    bump = declared(c, "fun_decls", "syntax::parser::bump")
    require(call["call"]["func"]["Regular"]["kind"] == {"Fun": bump["def_id"]}, "bump")
    require(all(set(s["kind"]) <= {"StorageDead", "StorageLive", "Borrowck", "PlaceMention"}
                for s in seq[j + 1:i]), "bump result")
    token = call["dest"]
    decl = c["type_decls"][token["ty"]["Untagged"]["Adt"]["id"]]
    require(name(decl) == "feelite::syntax::token::Token" and
            decl["kind"]["Struct"][0]["name"] == "kind", "token fields")
    actual = switch["data"]["scrutinee"]["Discriminant"]
    require(actual["kind"] == {"Projection": [token, {"Field": [None, 0]}]}, "token kind")
    select(c, switch, "syntax::token::TokenKind", "Number")


USIZE = {"Untagged": {"Scalar": {"Integer": {"Unsigned": "Usize"}}}}
INITIAL = "INITIAL_FRACTIONAL"


def constant(value):
    integer = {"Integer": {"Unsigned": ["Usize", str(value)]}}
    return {"Use": [{"Const": {"Untagged": {"kind": integer, "ty": USIZE}}}, "Yes"]}


def initial(c, digits, assign):
    funcs = c["fun_decls"]
    globals_ = c["global_decls"]
    original = declared(c, "global_decls", "number::literal::DECIMAL_DIGITS")
    require(original["global_kind"] == "NamedConst" and original["ty"] == USIZE, "constant")
    call, args = original["value"]["Untagged"]["kind"]["Call"]
    old = call["kind"]["Fun"]
    init = funcs[old]
    require(not args and init["signature"]["inputs"] == [] and init["signature"]["output"] == USIZE
            and init["src"]["GlobalInitializer"]["id"] == original["def_id"], "initializer")
    require([s["kind"] for s in statements(init)] == [
        {"StorageLive": 0}, {"Assign": [{"kind": {"Local": 0}, "ty": USIZE}, constant(38)]}, "Return"
    ], "constant body")
    require(not any(x and name(x).split("::")[-1] == INITIAL for x in globals_ + funcs), "constant name")
    gid, fid = len(globals_), len(funcs)
    g, f = deepcopy(original), deepcopy(init)
    for item, ident in ((g, gid), (f, fid)):
        item["def_id"] = ident
        meta = item["item_meta"]
        meta["name"][-1] = {"Ident": [INITIAL, 0]}
        meta["source_text"] = None
        meta["span"] = assign["span"]
    g["value"]["Untagged"]["kind"]["Call"][0]["kind"]["Fun"] = fid
    ref = f["src"]["GlobalInitializer"]
    ref["id"] = gid
    for key in ("short_names", "item_names"):
        for kind, src, dst in (("Global", original["def_id"], gid), ("Fun", old, fid)):
            entry, = (x for x in c[key] if x["key"] == {kind: src})
            c[key].append(dict(key={kind: dst}, value=entry["value"][:-1] + [g["item_meta"]["name"][-1]]))
    fresh = count(1 + max(x["id"] for x in nodes(funcs) if "span" in x and isinstance(x.get("id"), int)))
    for node in nodes(f["body"]):
        if "span" in node and "id" in node and ("kind" in node or "statements" in node):
            node.update(id=next(fresh), span=assign["span"])
    slot = assign["kind"]["Assign"]
    statements(f)[1]["kind"]["Assign"][1] = slot[1]
    slot[1] = {"Use": [{"Read": {"kind": {"Global": deepcopy(ref)}, "ty": USIZE}}, "Yes"]}
    funcs.append(f)
    globals_.append(g)
    ordered = c["ordered_decls"]
    pos = ordered.index({"Fun": {"NonRec": digits["def_id"]}})
    ordered[pos:pos] = [{"Fun": {"NonRec": fid}}, {"Global": {"NonRec": gid}}]


def bare(c):
    digits = declared(c, "fun_decls", "number::literal::digits")
    seq = statements(digits)
    fields = digits["body"]["Structured"]["locals"]
    locals_ = fields["locals"]
    require(fields["arg_count"] == 2 and locals_[2]["name"] == "style", "style argument")
    style, = (s["kind"]["Switch"] for s in seq if "Switch" in s["kind"] and
              s["kind"]["Switch"]["data"]["scrutinee"].get("Discriminant", {}).get("kind") == {"Local": 2})
    require(style["data"]["fallback"] is None and len(style["branches"]) == 2, "style arms")
    require(style["data"]["scrutinee"]["Discriminant"]["ty"] == locals_[2]["ty"], "style type")
    select(c, style, "number::literal::TextStyle", "Bare")
    fractional, = (x for x in locals_ if x["name"] == "fractional")
    slot = fractional["index"]
    require(locals_[slot] is fractional and fractional["ty"] == USIZE, "fractional counter")
    loop, = (i for i, s in enumerate(seq) if "Loop" in s["kind"])
    point, = (i for i, s in enumerate(seq[:loop]) if "Assign" in s["kind"] and
              s["kind"]["Assign"][0]["kind"] == {"Local": slot})
    require(point > 0 and seq[point - 1]["kind"] == {"StorageLive": slot}, "first assignment")
    require(seq[point]["kind"] == {"Assign": [{"kind": {"Local": slot}, "ty": USIZE}, constant(0)]},
            "fractional zero")
    initial(c, digits, seq[point])


def cursor(c):
    funcs = c["fun_decls"]
    bump = declared(c, "fun_decls", "syntax::parser::bump")
    current = declared(c, "fun_decls", "syntax::parser::current")
    tag = {"Ident": ["after_current", 0]}
    require(not any(f and f["item_meta"]["name"][-1] == tag for f in funcs), "helper name")
    require(bump["item_meta"]["name"][:-1] == current["item_meta"]["name"][:-1], "parser methods")
    seq = statements(bump)
    fields = bump["body"]["Structured"]["locals"]
    local = fields["locals"]

    def slot(i):
        return {"kind": {"Local": i}, "ty": local[i]["ty"]}

    token = declared(c, "type_decls", "syntax::token::Token")
    parser = declared(c, "type_decls", "syntax::parser::Parser")
    signature = bump["signature"]
    receiver, = signature["inputs"]
    lifetime, ty, access = receiver["Untagged"]["Ref"]
    region, = ty["Untagged"]["Adt"]["generics"]["regions"]
    require(access == "Mut" and ty["Untagged"]["Adt"]["id"] == parser["def_id"] and
            [region, lifetime] == [{"Var": {"Free": i}} for i in range(2)] and
            len(bump["generics"]["regions"]) == 2 and
            signature["output"]["Untagged"]["Adt"]["id"] == token["def_id"] and
            signature["output"]["Untagged"]["Adt"]["generics"]["regions"] == [region] and
            current["signature"] == dict(signature, inputs=[
                {"Untagged": {"Ref": [lifetime, ty, "Shared"]}}]), "current lifetimes")
    borrow, obj, kind = local[1]["ty"]["Untagged"]["Ref"]
    source, = obj["Untagged"]["Adt"]["generics"]["regions"]
    require(fields["arg_count"] == 1 and kind == "Mut" and
            obj["Untagged"]["Adt"]["id"] == parser["def_id"] and
            all(local[i]["ty"]["Untagged"]["Adt"]["id"] == token["def_id"] for i in (0, 2)),
            "cursor argument types")
    kinds = [s["kind"] for s in seq]
    require(kinds[:4] == [{"StorageLive": i} for i in (0, 10, 2, 3)] and
            kinds[6] == {"StorageDead": 3} and local[10]["ty"] == USIZE and
            kinds[-4:] == [{"StorageDead": 2}, {"StorageDead": 10}, {"StorageDead": 1}, "Return"],
            "current lifetime")
    dest, expr = kinds[4]["Assign"]
    ref = expr["Ref"]
    require(dest == slot(3) and ref["kind"] == "Shared" and
            ref["place"]["kind"] == {"Projection": [slot(1), "Deref"]} and
            ref["ptr_metadata"]["Const"]["Untagged"]["kind"] == {"Adt": [None, []]}, "receiver")
    step = kinds[5]["Call"]
    before = step["call"]
    f = before["func"]["Regular"]
    require(f["kind"] == {"Fun": current["def_id"]} and before["args"] == [{"Move": slot(3)}] and
            before["safety"] == "Inherit" and step["dest"] == slot(2) and
            [x["kind"] for x in step["on_unwind"]["statements"]] ==
            [{"StorageDead": 10}, {"StorageDead": 1}, "UnwindResume"], "current call")
    result, value = kinds[-5]["Assign"]
    require(result == slot(0) and value["Use"][0]["Copy"][0] == slot(2), "returned token")
    for node in nodes(seq[7:-4]):
        require(node.get("Local") != 3 and not ({"Drop", "Call"} & node.keys()), "retained borrow")
    old, new = bump["def_id"], len(funcs)
    helper = deepcopy(bump)
    helper["def_id"] = new
    helper["item_meta"]["name"][-1] = tag
    helper["item_meta"]["started_from"] = False
    helper["signature"]["inputs"].append(helper["signature"]["output"])
    helper["body"]["Structured"]["locals"]["arg_count"] = 2
    del statements(helper)[2:7]
    funcs.append(helper)
    for key in ("short_names", "item_names"):
        entry, = (x for x in c[key] if x["key"] == {"Fun": old})
        c[key].append(dict(key={"Fun": new}, value=entry["value"][:-1] + [tag]))
    order = c["ordered_decls"]
    order.insert(order.index({"Fun": {"NonRec": old}}), {"Fun": {"NonRec": new}})
    invoke = deepcopy(seq[5])
    step = invoke["kind"]["Call"]
    step["dest"] = slot(0)
    step["call"]["args"] = [{"Move": slot(1)}, {"Move": slot(2)}]
    f = step["call"]["func"]["Regular"]
    f["kind"]["Fun"] = new
    f["generics"]["regions"] = [source, borrow]
    ids = count(1 + max(x["id"] for x in nodes(funcs) if "span" in x and isinstance(x.get("id"), int)))
    for x in nodes(invoke):
        if "span" in x and isinstance(x.get("id"), int):
            x["id"] = next(ids)
    seq[7:-4] = [invoke]


def option(c, seq, i, function):
    producer, _, _ = call(c, seq[i - 2], function)
    switch = seq[i]["kind"]["Switch"]
    data = switch["data"]
    obj = data["scrutinee"]["Discriminant"]
    adt = obj["ty"]["Untagged"]["Adt"]
    enum = c["type_decls"][adt["id"]]
    (key, arm), = data["branches"]
    require(obj == producer["dest"] and name(enum) == "core::option::Option" and
            [v["name"] for v in enum["kind"]["Enum"]] == ["None", "Some"] and
            key["Untagged"]["kind"] == {"Discriminant": [adt, 1]} and arm == 0 and
            data["fallback"] == 1, "option test")
    some, none = switch["branches"]
    return some["statements"], none["statements"]


def symbols(c, caller, group):
    switch = group[-1]["kind"]["Switch"]
    test = switch["data"]
    arg = test["scrutinee"]["Value"]
    labels = {key["Untagged"]["kind"]["Char"]: (key, i) for key, i in test["branches"]}
    require(len(labels) == len(test["branches"]) and set(labels) >= set("+-*<>"), "lexer symbols")
    require(local(arg["Copy"][0]) == 45 and arg["Copy"][0]["ty"] == {"Untagged": {"Scalar": "Char"}},
            "operator scrutinee")
    slots = caller["body"]["Structured"]["locals"]["locals"]
    serial = fresh_ids(c)

    def stmt(k):
        return dict(group[-1], id=next(serial), kind=k)

    flag = {"Untagged": {"Scalar": "Bool"}}
    no = [stmt("UndefinedBehavior")]
    for ch in "><*-+":
        key, index = labels[ch]
        arm = switch["branches"][index]
        n = len(slots)
        slots.append(dict(slots[0], index=n, name=None, ty=flag, span=group[-1]["span"]))
        result = {"kind": {"Local": n}, "ty": flag}
        put = stmt({"Assign": [result, {"BinaryOp": ["Eq", arg, {"Const": key}]}]})
        cond = {"scrutinee": {"Value": {"Move": result}},
                "branches": [[{"Untagged": {"kind": {"Bool": False}, "ty": flag}}, 1]], "fallback": 0}
        yes = dict(arm, statements=[stmt({"StorageDead": n})] + arm["statements"])
        bad = dict(arm, id=next(serial), statements=[stmt({"StorageDead": n})] + no)
        no = [stmt({"StorageLive": n}), put, stmt({"Switch": {"data": cond, "branches": [yes, bad]}})]
    group[-1:] = no


def lexer(c):
    def test(seq, i, yes, what):
        switch = seq[i]["kind"]["Switch"]
        prev = seq[i - 1]
        if what == "ascii":
            dest = call(c, prev, "core::char::methods::is_ascii")[0]["dest"]
        else:
            dest, expr = prev["kind"]["Assign"]
            op, a, b = expr["BinaryOp"]
            if what == "width":
                length = call(c, seq[i - 3], "feelite::syntax::token::numeric_width")[0]["dest"]
                require(op == "Le" and a == constant(1)["Use"][0] and
                        b["Copy"][0] == length, "positive width")
            else:
                copy, rhs = seq[i - 2]["kind"]["Assign"]
                require(a == {"Move": copy}, "compared value")
                if what in ("first", "last"):
                    at = what == "first"
                    checked = call(c, seq[i - 7], "feelite::syntax::names::name_prefix_len")[0]
                    require(op == "Ne" and b == constant(0)["Use"][0] and
                            rhs["Use"][0]["Copy"][0] == checked["dest"] and
                            checked["call"]["args"][1] == {"Const": scalar("Bool", {"Bool": at})},
                            "name guard")
                else:
                    require(op == "Eq" and b == {"Const": scalar("Char", {"Char": what})} and
                            rhs["Use"][0]["Copy"][0] == char, "ASCII character")
        require(switch["data"] == {"scrutinee": {"Value": {"Move": dest}},
                "branches": [[scalar("Bool", {"Bool": False}), 1]], "fallback": 0}, "test " + what)
        left, right = switch["branches"]
        keep, omit = (left, right) if yes else (right, left)
        if what not in ("first", "width"):
            reject(omit["statements"])
        return keep["statements"]

    funcs = c["fun_decls"]
    lead = "syntax::token::next"
    seq = statements(declared(c, "fun_decls", lead))
    anonymous = test(seq, 50, False, "first")
    read, absent = option(c, anonymous, 12, "core::str::iter::next")
    require(len(absent) == 15, "EOF")
    char = read[1]["kind"]["Assign"][0]
    plain = test(read, 8, False, "?")
    ascii_path = test(plain, 5, True, "ascii")
    after_quote = test(ascii_path, 14, False, '"')
    number = test(after_quote, 12, True, "width")
    exp, tail = option(c, number, 25, "feelite::syntax::token::exponent_width")
    numeric_inputs(c, seq, after_quote, number, exp, tail)
    test(tail, 11, False, "last")

    machine = declared(c, "fun_decls", lead)
    yes = seq[50]["kind"]["Switch"]["branches"][0]["statements"]
    require(len(yes) == 33, "word emission")
    nfc = call(c, yes[27], "feelite::syntax::names::nfc")[0]
    boolean_test(yes[28], nfc["dest"])
    pairs = after_quote[12]["kind"]["Switch"]["branches"][1]["statements"]
    require(len(pairs) == 49, "operator selection")
    call(c, pairs[45], "core::iter::traits::iterator::Iterator::find")
    single = pairs[48]["kind"]["Switch"]["branches"][1]["statements"]
    symbols(c, machine, single)

    require(name(funcs[56]) == "feelite::syntax::token::next::call_once" and
            name(funcs[57]) == "feelite::syntax::token::next::call_mut", "token closures")
    funcs[56]["body"] = "Opaque"
    require(name(funcs[48]) == "core::str::starts_with", "prefix call")
    seen = []
    for f in funcs:
        if not f:
            continue
        for v in nodes(f["body"]):
            if v.get("kind") != {"Fun": 48}:
                continue
            ref, = v["generics"]["trait_refs"]
            p = ref["skip_binder"]["Untagged"]
            trait = c["trait_decls"][p["trait_decl_ref"]["id"]]
            impl = c["trait_impls"][p["kind"]["TraitImpl"]["id"]]
            require(name(trait) == "core::str::pattern::Pattern" and name(impl) == "core::str::pattern" and
                    p["trait_decl_ref"]["generics"]["types"] == v["generics"]["types"], "prefix pattern")
            seen.append(f["def_id"])
            v["generics"]["trait_refs"] = []
    require(seen == [machine["def_id"], 57] and len(funcs[48]["generics"]["trait_clauses"]) == 1, "prefix users")
    funcs[48]["generics"]["trait_clauses"] = []
    trim_patterns(c, [funcs[56]], keep_starts_with=True)


def trim_patterns(c, closures, keep_starts_with=False):
    funcs = c["fun_decls"]

    def unused(row):
        key, = row
        category = {"TraitDecl": "trait_decls", "TraitImpl": "trait_impls",
                    "Type": "type_decls", "Fun": "fun_decls"}
        if key not in category or "NonRec" not in row[key]:
            return False
        f = c[category[key]][row[key]["NonRec"]]
        return name(f).startswith("core::str::pattern") or (not keep_starts_with and name(f) == "core::str::starts_with")

    order = c["ordered_decls"]
    removed = {row["Fun"]["NonRec"] for row in order if "Fun" in row and unused(row)}
    removed.update(f["def_id"] for f in closures)
    for f in funcs:
        if f and f["def_id"] not in removed:
            require(all(x.get("Fun") not in removed for x in nodes(f["body"])), "reachable excluded call")
    c["ordered_decls"] = [row for row in order if not unused(row)]


def numeric_inputs(c, seq, prior, number, exp, tail):
    def copy(stmt, source):
        place, use = stmt["kind"]["Assign"]
        require(use["Use"][0]["Copy"][0] == source, "numeric input")
        return place

    rest = seq[38]["kind"]["Assign"][0]
    index = "core::str::traits::index"
    names = "feelite::syntax::names::name_prefix_len"
    initial, _, _ = call(c, seq[43], names)
    view, _, _ = call(c, prior[6], "core::str::as_bytes")
    size, _, _ = call(c, prior[9], "feelite::syntax::token::numeric_width")
    require(initial["call"]["args"][0] == reborrow(seq[42], rest) and
            view["call"]["args"] == [reborrow(prior[5], rest)] and
            size["call"]["args"] == [reborrow(prior[7], view["dest"])], "numeric receiver")
    saved = copy(number[1], size["dest"])
    width, init = number[4]["kind"]["Assign"]
    require(init["Use"][0] == {"Move": copy(number[3], saved)}, "numeric width")
    start = copy(number[12], width)
    bounds, args = number[13]["kind"]["Assign"]
    shape, fields = args["Aggregate"]
    part, _, _ = call(c, number[15], index)
    require(name(c["type_decls"][shape["Adt"][0]["id"]]) == "core::ops::range::RangeFrom"
            and fields == [{"Move": start}] and part["call"]["args"] ==
            [reborrow(number[9], rest), {"Move": bounds}], "numeric suffix")
    after = reborrow(number[18], part["dest"])["Move"]
    marker, _, _ = call(c, number[23], "feelite::syntax::token::exponent_width")
    suffix, _, _ = call(c, tail[4], names)
    require(marker["call"]["args"] == [reborrow(number[22], after)] and
            suffix["call"]["args"][0] == reborrow(tail[3], after), "numeric tail")
    delta, value = exp[1]["kind"]["Assign"]
    projection = value["Use"][0]["Copy"][0]["kind"]["Projection"]
    total, add = exp[7]["kind"]["Assign"]
    op, a, b = add["BinaryOp"]
    end, result = exp[8]["kind"]["Assign"]
    require(projection == [marker["dest"], {"Field": [1, 0]}] and op == {"Add": "Panic"} and
            a["Copy"][0] == copy(exp[4], width) and b["Copy"][0] == copy(exp[6], delta) and
            result["Use"][0] == {"Move": total}, "exponent end")
    full, _, _ = call(c, exp[15], names)
    outcome, test = exp[23]["kind"]["Assign"]
    require(full["call"]["args"] == [reborrow(exp[14], rest), {"Const": scalar("Bool", {"Bool": False})}]
            and test["BinaryOp"] == ["Le", {"Move": copy(exp[20], full["dest"])},
                                     {"Move": copy(exp[22], end)}] and
            exp[24]["kind"]["Switch"]["data"] == {"scrutinee": {"Value": {"Move": outcome}},
                "branches": [[scalar("Bool", {"Bool": False}), 1]], "fallback": 0}, "exponent or name")


def reborrow(stmt, base):
    place, expr = stmt["kind"]["Assign"]
    ref = expr["Ref"]
    _, pointee, access = base["ty"]["Untagged"]["Ref"]
    require(access == ref["kind"] == "Shared" and
            ref["place"] == {"kind": {"Projection": [base, "Deref"]}, "ty": pointee} and
            ref["ptr_metadata"]["Read"]["kind"] == {"Projection": [base, "PtrMetadata"]} and
            place["ty"]["Untagged"]["Ref"][1:] == [pointee, "Shared"], "string reborrow")
    return {"Move": place}


def iterator_witness(c, witness, inputs, method):
    instance = witness["skip_binder"]["Untagged"]
    bound = instance["trait_decl_ref"]
    ref = instance["kind"]["TraitImpl"]
    impl = c["trait_impls"][ref["id"]]
    entry = impl["methods"][0]["skip_binder"]
    step = c["fun_decls"][entry["id"]]
    require(name(c["trait_decls"][bound["id"]]) == "core::iter::traits::iterator::Iterator" and
            bound["generics"]["types"] == inputs and bound["id"] == impl["impl_trait"]["id"] and
            not impl["is_negative"] and name(step) == method + "::next" and
            step["src"]["TraitImpl"]["impl_ref"]["id"] == ref["id"], "byte iterator")
    return ref["generics"]


def digit_instance(c, row, method, receiver, ty, b, boolean):
    spec = row["impl_trait"]
    arg = spec["generics"]["types"][1]
    args = arg["Untagged"]["Adt"]
    link, = row["methods"]
    f = c["fun_decls"][link["skip_binder"]["id"]]
    origin = f["src"]["TraitImpl"]
    require(args["builtin"] == "Tuple" and args["generics"]["types"] ==
            [{"Untagged": {"Ref": [{"Var": {"Free": 0}}, b, "Shared"]}}] and
            spec["generics"]["types"] == [ty, arg, boolean] and not row["is_negative"] and
            name(f) == "core::num::" + method and origin["impl_ref"]["id"] == row["def_id"] and
            origin["trait_ref"] == spec and f["signature"]["inputs"] == [receiver, arg] and
            f["signature"]["output"] == boolean and not f["signature"]["is_unsafe"], "digit adapter")
    return arg


def exponent(c):
    target = declared(c, "fun_decls", "syntax::token::exponent_width")
    seq = statements(target)
    source, view = seq[7]["kind"]["Assign"]
    base, deref = view["Ref"]["place"]["kind"]["Projection"]
    require(deref == "Deref" and base["kind"] == {"Local": 1} and view["Ref"]["kind"] == "Shared"
            and view["Ref"]["ptr_metadata"]["Read"]["kind"] == {"Projection": [base, "PtrMetadata"]},
            "strip input")
    arg, init = seq[9]["kind"]["Assign"]
    result, site, strip = call(c, seq[10], "core::str::strip_prefix")
    char = {"Untagged": {"Scalar": "Char"}}
    size = constant(2)["Use"][0]["Const"]
    pattern = {"Array": [char, size, None]}
    letters = [{"Const": scalar("Char", {"Char": ch})} for ch in "eE"]
    require(init == {"Aggregate": [pattern, letters]} and arg["ty"] == {"Untagged": pattern} and
            result["call"]["args"] == [{"Move": source}, {"Move": arg}] and
            site["generics"]["types"] == [arg["ty"]], "exponent pattern")
    clause, = strip["generics"]["trait_clauses"]
    tyvar = {"Untagged": {"TypeVar": {"Free": 0}}}
    bound = clause["trait_"]["skip_binder"]
    trait = c["trait_decls"][bound["id"]]
    require(strip["body"] == "Opaque" and len(strip["generics"]["types"]) == 1 and
            strip["signature"]["inputs"][1] == tyvar and name(trait) == "core::str::pattern::Pattern"
            and bound["generics"]["types"] == [tyvar], "strip_prefix bound")
    witness, = site["generics"]["trait_refs"]
    implementation = witness["skip_binder"]["Untagged"]
    impl = implementation["kind"]["TraitImpl"]
    declaration = c["trait_impls"][impl["id"]]
    parameter = {"Untagged": {"kind": {"Var": {"Free": 0}}, "ty": USIZE}}
    require(implementation["trait_decl_ref"]["id"] == bound["id"] == declaration["impl_trait"]["id"]
            and implementation["trait_decl_ref"]["generics"]["types"] == [arg["ty"]]
            and impl["generics"]["const_generics"] == [size] and not declaration["is_negative"]
            and declaration["impl_trait"]["generics"]["types"] ==
            [{"Untagged": {"Array": [char, parameter, None]}}], "character array pattern")
    decision, _, _ = call(c, seq[13], "core::option::branch")
    switch = seq[15]["kind"]["Switch"]
    test = switch["data"]
    obj = test["scrutinee"]["Discriminant"]
    adt = obj["ty"]["Untagged"]["Adt"]
    flow = c["type_decls"][adt["id"]]
    require(decision["call"]["args"] == [{"Move": result["dest"]}] and
            obj == decision["dest"] and name(flow) == "core::ops::control_flow::ControlFlow" and
            [v["name"] for v in flow["kind"]["Enum"]] == ["Continue", "Break"] and
            test["fallback"] is None and
            [(k["Untagged"]["kind"], i) for k, i in test["branches"]] ==
            [({"Discriminant": [adt, n]}, n) for n in range(2)], "option branch")
    cont, stop = switch["branches"]
    prior = stop["statements"]
    converted, _, _ = call(c, prior[4], "core::option::from_residual")
    require(not cont["statements"] and prior[-1]["kind"] == "Return" and
            converted["dest"]["kind"] == {"Local": 0}, "no exponent")
    sign, second, same = call(c, seq[28], "core::str::strip_prefix")
    sign_pair, sign_init = seq[27]["kind"]["Assign"]
    sign_chars = [{"Const": scalar("Char", {"Char": ch})} for ch in "+-"]
    require(same is strip and sign_init == {"Aggregate": [pattern, sign_chars]} and
            sign_pair["ty"] == arg["ty"] and sign["call"]["args"][1] == {"Move": sign_pair} and
            second["generics"]["types"] == site["generics"]["types"] and
            second["generics"]["trait_refs"] == site["generics"]["trait_refs"] and
            sum(x.get("Fun") == strip["def_id"] for x in nodes(seq)) == 2, "exponent sign")
    field, copied = seq[17]["kind"]["Assign"]
    tail, use = seq[18]["kind"]["Assign"]
    projection = copied["Use"][0]["Copy"][0]["kind"]["Projection"]
    unsigned, _, _ = call(c, seq[33], "core::option::unwrap_or")
    stream, _, _ = call(c, seq[42], "core::str::bytes")
    require(projection == [obj, {"Field": [0, 0]}] and use["Use"][0]["Copy"][0] == field and
            sign["call"]["args"][0] == reborrow(seq[25], tail) and
            unsigned["call"]["args"] == [{"Move": sign["dest"]}, reborrow(seq[32], tail)] and
            stream["call"]["args"] == [reborrow(seq[41], unsigned["dest"])], "signed exponent source")
    strip["signature"]["inputs"][1] = arg["ty"]
    strip["generics"]["types"] = []
    strip["generics"]["trait_clauses"] = []
    for instance in (site, second):
        instance["generics"]["types"] = []
        instance["generics"]["trait_refs"] = []
    trim_patterns(c, [])
    digit_callback(c, target)


def digit_callback(c, target):
    seq = statements(target)
    ops = "core::iter::traits::iterator::Iterator::"
    idx, = [i for i, s in enumerate(seq) if isinstance(s["kind"], dict) and "Call" in s["kind"]
            and name(c["fun_decls"][s["kind"]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"]]) ==
            ops + "take_while"]
    stream, _, _ = call(c, seq[idx - 2], "core::str::bytes")
    scan, ref, _ = call(c, seq[idx], ops + "take_while")
    length, _, _ = call(c, seq[idx + 2], ops + "count")
    receiver, pred = scan["call"]["args"]
    require(receiver == {"Move": stream["dest"]} and
            length["call"]["args"] == [{"Move": scan["dest"]}], "exponent digit stream")
    arg = pred["Const"]["Untagged"]
    ty = deepcopy(arg["ty"])
    item = ty["Untagged"]["FnDef"]
    digit = arg["kind"]["FnDef"]["kind"]["Fun"]
    method = c["fun_decls"][digit]
    b = {"Untagged": {"Scalar": {"Integer": {"Unsigned": "U8"}}}}
    sig = method["signature"]
    require(name(method) == "core::num::is_ascii_digit" and
            sig["inputs"] == [{"Untagged": {"Ref": [{"Var": {"Free": 0}}, b, "Shared"]}}] and
            sig["output"] == {"Untagged": {"Scalar": "Bool"}} and not sig["is_unsafe"] and
            item["skip_binder"]["kind"] == {"Fun": digit} and not item["outlives"] and
            len(item["regions"]) == 1 and ref["generics"]["types"][1] == ty, "digit method")
    implementations = [x for x in c["trait_impls"] if x and
                       x["impl_trait"]["generics"]["types"][:1] == [ty]]
    traits = {name(c["trait_decls"][x["impl_trait"]["id"]]): x["def_id"] for x in implementations}
    mut = "core::ops::function::FnMut"
    witness = ref["generics"]["trait_refs"][1]["skip_binder"]["Untagged"]["kind"]["TraitImpl"]
    require(len(implementations) == 2 and set(traits) == {mut, "core::ops::function::FnOnce"} and
            witness["id"] == traits[mut], "digit method instances")
    once = "core::ops::function::FnOnce"
    boolean = sig["output"]
    im = c["trait_impls"][traits[mut]]
    io = c["trait_impls"][traits[once]]
    self_mut = {"Untagged": {"Ref": [{"Var": {"Free": 1}}, ty, "Mut"]}}
    param = digit_instance(c, im, "call_mut", self_mut, ty, b, boolean)
    other = digit_instance(c, io, "call_once", ty, ty, b, boolean)
    parent, = im["implied_trait_refs"]
    implied = parent["skip_binder"]["Untagged"]
    require(param == other and implied["kind"]["TraitImpl"]["id"] == io["def_id"] and
            implied["trait_decl_ref"] == io["impl_trait"], "digit parent")
    actual = ref["generics"]["trait_refs"][1]
    callback = actual["skip_binder"]["Untagged"]["trait_decl_ref"]
    arg_ty = deepcopy(param)
    arg_ty["Untagged"]["Adt"]["generics"]["types"][0]["Untagged"]["Ref"][0] = {"Var": {"Bound": [0, 0]}}
    require(len(actual["regions"]) == 1 and callback["id"] == im["impl_trait"]["id"] and
            callback["generics"]["types"] == [ty, arg_ty, boolean], "digit callback input")
    concrete = ref["generics"]
    types = concrete["types"]
    byte_type = types[0]["Untagged"]["Adt"]
    take_type = scan["dest"]["ty"]["Untagged"]["Adt"]
    byte_path = "core::str::iter"
    take_path = "core::iter::adapters::take_while"
    require(name(c["type_decls"][byte_type["id"]]) == byte_path + "::Bytes" and
            name(c["type_decls"][take_type["id"]]) == take_path + "::TakeWhile" and
            types[1:] == [ty, b] and stream["dest"]["ty"]["Untagged"]["Adt"]["id"] == byte_type["id"] and
            take_type["generics"]["types"][0]["Untagged"]["Adt"]["id"] == byte_type["id"] and
            take_type["generics"]["types"][1:] == [ty], "exponent iterator types")
    iterator_witness(c, concrete["trait_refs"][0], [types[0], b], byte_path)
    used = length["call"]["func"]["Regular"]["generics"]
    take = iterator_witness(c, used["trait_refs"][0], used["types"], take_path)
    adapter = used["types"][0]["Untagged"]["Adt"]
    require(used["types"][1:] == [b] and adapter["id"] == take_type["id"] and
            adapter["generics"]["types"] == take["types"][:2] and
            take["types"][1:] == [ty, b], "count adapter")
    def shape_only(generic):
        out = deepcopy(generic)
        labels = {}
        for x in nodes(out):
            if set(x) == {"Body"} and isinstance(x["Body"], int):
                x["Body"] = labels.setdefault(x["Body"], len(labels))
        return out
    require(shape_only(take) == shape_only(concrete), "count iterator arguments")
    unit = next({"Untagged": x} for x in nodes(c) if isinstance(x.get("Adt"), dict) and
                x["Adt"].get("builtin") == "Tuple" and not x["Adt"]["generics"]["types"])
    shape = unit["Untagged"]["Adt"]
    require(shape["builtin"] == "Tuple" and not shape["generics"]["types"], "unit")
    fields = target["body"]["Structured"]["locals"]["locals"]
    slot = len(fields)
    stmt = seq[idx]
    fields.append(dict(fields[1], name=None, index=slot, ty=unit, span=stmt["span"], mutable=True,
                       borrowck_constraints=[], drop_flag_for=None))
    place = {"kind": {"Local": slot}, "ty": unit}
    scan["call"]["args"][1] = {"Move": place}
    ids = count(1 + max(x["id"] for x in nodes(c["fun_decls"]) if
                        "span" in x and isinstance(x.get("id"), int)))
    init = {"Assign": [place, {"Aggregate": [{"Adt": [shape, None, None]}, []]}]}
    seq[idx:idx + 1] = [dict(stmt, id=next(ids), kind={"StorageLive": slot}), dict(stmt, id=next(ids), kind=init),
                  stmt, dict(stmt, id=next(ids), kind={"StorageDead": slot})]
    for x in nodes(c):
        if x == ty:
            x.update(unit)
    require(not any("FnDef" in x for x in nodes(c)), "unrelated function item")


def lifetime(seq, live, dead, drops):
    kinds = [st["kind"] for st in seq if isinstance(st["kind"], dict)]
    require([k["StorageLive"] for k in kinds if "StorageLive" in k] == live and
            [k["StorageDead"] for k in kinds if "StorageDead" in k] == dead and
            [(local(k["Drop"]["place"]), k["Drop"]["kind"]) for k in kinds if "Drop" in k] ==
            [(slot, "Conditional") for slot in drops], "scan storage")


def scan_result(c, finish):
    def pack(stmt, dest, path, variant, args):
        target, rhs = stmt["kind"]["Assign"]
        ty, fields = rhs["Aggregate"]
        adt, tag, slot = ty["Adt"]
        obj = c["type_decls"][adt["id"]]
        require(local(target) == dest and name(obj) == path and tag == variant and slot is None and
                [local(x["Move"]) for x in fields] == args, path + " fields")
        return obj

    require(len(finish) == 15 and finish[-1]["kind"] == {"Break": 0}, "EOF exit")
    lifetime(finish, [19, 20, 21], [21, 20, 19, 18], [21, 20, 19])
    moved(finish[2], 20, 4)
    moved(finish[4], 21, 5)
    pair = pack(finish[5], 19, "feelite::syntax::token::CompileTokens", None, [20, 21])
    result = pack(finish[10], 0, "core::result::Result", 0, [19])
    require([f["name"] for f in pair["kind"]["Struct"]] == ["tokens", "text"] and
            result["kind"]["Enum"][0]["name"] == "Ok", "scan return")


def scan_step(c, step):
    require(len(step) == 39 and step[-1]["kind"] == {"Continue": 0}, "scan step")
    lifetime(step, [6, 7, 8, 9, 10, 11, 14, 15, 16, 17, 18], [10, 9, 8, 14, 11, 7, 17, 16, 15, 18, 6], [7])
    lexer, state = ref_to(step[4], "TwoPhaseMut")
    text, storage = ref_to(step[7], "Mut")
    borrow, referent = ref_to(step[8], "TwoPhaseMut")
    require((local(lexer), local(state), local(text), local(storage), local(borrow)) ==
            (9, 2, 11, 5, 10) and projection(referent, "Deref") == text, "scan receiver")
    invoke(c, step[9], "feelite::syntax::token::next", 8, [9, 10])
    flow = invoke(c, step[12], "core::result::branch", 7, [8])
    question = step[14]["kind"]["Switch"]
    data = question["data"]
    obj, ty, tags = variants(c, data, "core::ops::control_flow::ControlFlow")
    require(obj == flow and tags == ["Continue", "Break"] and data["fallback"] is None and
            [(k["Untagged"]["kind"], i) for k, i in data["branches"]] ==
            [({"Discriminant": [ty, i]}, i) for i in (0, 1)], "scan residual test")
    success, failure = map(sequence, question["branches"])
    require(not success and len(failure) == 12 and failure[-1]["kind"] == {"Break": 0}, "scan error")
    lifetime(failure, [12, 13], [13, 12, 11, 7], [12, 7])
    dest, value = failure[1]["kind"]["Assign"]
    require(local(dest) == 12 and projection(value["Use"][0]["Move"], {"Field": [1, 0]}) == flow,
            "scan diagnostic")
    moved(failure[3], 13, 12)
    invoke(c, failure[4], "core::result::from_residual", 0, [13])
    dest, src = copied(step[16])
    token, copy = copied(step[17])
    require(local(token) == 6 and copy == dest and local(dest) == 14 and
            projection(src, {"Field": [0, 0]}) == flow, "scan token")
    target, vec = ref_to(step[25], "TwoPhaseMut")
    value, pushed = copied(step[27])
    require(local(target) == 16 and local(vec) == 4 and local(value) == 17 and pushed == token, "token push")
    invoke(c, step[28], "alloc::vec::push", 15, [16, 17])
    require([step[i]["kind"] for i in (29, 30, 31, 32)] ==
            [{"StorageDead": i} for i in (17, 16, 15)] + [{"StorageLive": 18}], "scan flag scope")
    return failure, token


def scan(c):
    seq = statements(declared(c, "fun_decls", "syntax::token::scan"))
    require(len(seq) == 22 and seq[-1]["kind"] == "Return", "scan exit")
    lifetime(seq, [0, 2, 3, 4, 5], [3, 6, 5, 4, 2, 1], [5, 4])
    init, aggregate = seq[4]["kind"]["Assign"]
    ty, args = aggregate["Aggregate"]
    source, place = ref_to(seq[3], "Shared")
    lexer = declared(c, "type_decls", "syntax::token::Lexer")
    require(local(init) == 2 and ty["Adt"][0]["id"] == lexer["def_id"] and
            [f["name"] for f in lexer["kind"]["Struct"]] == ["source", "offset", "line", "column"] and
            local(projection(place, "Deref")) == 1 and local(source) == 3 and
            args == [{"Move": source}] + [constant(i)["Use"][0] for i in (0, 1, 1)], "scan start")
    invoke(c, seq[8], "alloc::vec::new", 4, [])
    invoke(c, seq[11], "alloc::vec::new", 5, [])
    step = sequence(seq[13]["kind"]["Loop"])
    failure, token = scan_step(c, step)
    test = step[34]["kind"]["Switch"]
    data = test["data"]
    kind, ty, tags = variants(c, data, "feelite::syntax::token::TokenKind")
    (key, arm), = data["branches"]
    tok = declared(c, "type_decls", "syntax::token::Token")
    mention = step[33]["kind"]["PlaceMention"]
    require([f["name"] for f in tok["kind"]["Struct"]] == ["kind", "span"] and
            projection(kind, {"Field": [None, 0]}) == token and mention["kind"] == kind["kind"] and
            mention["ty"]["Untagged"]["Adt"]["id"] == ty["id"] and
            key["Untagged"]["kind"] == {"Discriminant": [ty, tags.index("Eof")]} and
            arm == 0 and data["fallback"] == 1, "scan EOF test")
    yes, no = test["branches"]
    put, = sequence(yes)
    other, = sequence(no)
    flag, rhs = put["kind"]["Assign"]
    require(local(flag) == 18 and flag["ty"] == {"Untagged": {"Scalar": "Bool"}} and
            rhs == {"Use": [{"Const": scalar("Bool", {"Bool": True})}, "Yes"]} and
            other["kind"]["Assign"] == [flag, {"Use": [{"Const": scalar("Bool", {"Bool": False})}, "Yes"]}],
            "scan EOF flag")
    finish, again = boolean_test(step[35], flag)
    require(not again, "scan continue")
    scan_result(c, finish)
    ids = fresh_ids(c)
    failure[-1:] = deepcopy(seq[14:])
    finish[-1:] = seq[14:]
    yes["statements"] = finish
    no["statements"] = again
    recursive_scan(c, declared(c, "fun_decls", "syntax::token::scan"),
                   step[:35] + step[36:], seq[14:], ids)


def recursive_scan(c, f, step, end, ids):
    funcs = c["fun_decls"]
    seq = statements(f)
    method = {"Ident": ["scan_next", 0]}
    ident = {"Fun": len(funcs)}
    for key in ("short_names", "item_names"):
        row, = (r for r in c[key] if r["key"] == {"Fun": f["def_id"]})
        c[key].append({"key": ident, "value": [*row["value"][:-1], method]})
    work = deepcopy(f)
    work["def_id"] = len(funcs)
    work["item_meta"]["name"][-1] = method
    work["item_meta"]["source_text"] = None
    order = c["ordered_decls"]
    index = order.index({"Fun": {"NonRec": f["def_id"]}})
    order.insert(index, {"Fun": {"Rec": [work["def_id"]]}})
    funcs.append(work)
    fields = work["body"]["Structured"]["locals"]
    slots = fields["locals"]
    inputs = work["signature"]["inputs"]
    require([s["index"] for s in slots] == list(range(22)) and fields["arg_count"] == 1 and
            [slots[i]["name"] for i in (1, 2, 4, 5)] == ["source", "lexer", "tokens", "text"],
            "scan state")
    source, = inputs
    region, _, borrow = source["Untagged"]["Ref"]
    require(region == {"Var": {"Free": 0}} and borrow == "Shared" and len(work["generics"]["regions"]) == 1,
            "scan source region")
    fields["arg_count"] = 4
    active = (1, 2, 4, 5)
    for i in active[1:]:
        param = deepcopy(slots[i]["ty"])
        origin = [r for r in nodes(param) if "Body" in r]
        require(len(origin) == int(i != 5), "scan state region")
        for r in origin:
            r.clear()
            r.update(region)
        inputs.append(param)
    def place(i):
        return {"kind": {"Local": i}, "ty": slots[i]["ty"]}

    def recur(stmt):
        template = deepcopy(seq[8]["kind"]["Call"])
        call = template["call"]
        actual = place(1)["ty"]["Untagged"]["Ref"][0]
        call["func"]["Regular"] = {"kind": ident, "generics":
                                    {"regions": [actual], "types": [], "const_generics": [], "trait_refs": []}}
        call["args"] = [{"Move": place(i)} for i in active]
        template["dest"] = place(0)
        dead = [end[i] for i in (2, 4, 5)]
        template["on_unwind"]["statements"][:0] = deepcopy(dead)
        return [dict(stmt, kind={"Call": template}), *deepcopy(dead + end[6:])]

    go = recur(step[-1])
    first = recur(seq[13])
    part = [seq[0]] + step[:-1] + go
    value = clone(part, ids)
    require(all(x.get("Local") != 3 and x.get("StorageLive") != 3 and x.get("StorageDead") != 3
                for x in nodes(value)), "scan source temporary")
    for x in nodes(value):
        for key in ("StorageLive", "StorageDead", "Local"):
            if x.get(key, 0) >= 4:
                x[key] -= 1
    del slots[3]
    for i, slot in enumerate(slots):
        slot["index"] = i
    work["body"]["Structured"]["body"]["statements"] = value
    seq[13:] = clone(first, ids)


def no_spaces(c, step, byte):
    def small(n):
        return scalar({"Integer": {"Unsigned": "U8"}}, {"Integer": {"Unsigned": ["U8", str(n)]}})

    def first(arg):
        found = projection(projection(arg["Copy"][0], "Deref"), {"Field": [1, 0]})
        require(found == byte, "trivia byte")

    def space(arm):
        require(len(arm) == 20 and arm[-1]["kind"] == {"Continue": 0}, "space path")
        call(c, arm[8], "core::char::convert::from")
        call(c, arm[10], "feelite::syntax::token::advance")
        reject(arm)

    some, none = option(c, step, 24, "core::slice::first")
    require(len(some) == 3 and not none, "first byte branches")
    low, expr = some[0]["kind"]["Assign"]
    op, lo, arg = expr["BinaryOp"]
    first(arg)
    check, less = boolean_test(some[1], low)
    require(op == "Le" and lo == {"Const": small(9)} and len(check) == 2 and not less, "tab")
    high, expr = check[0]["kind"]["Assign"]
    op, arg, hi = expr["BinaryOp"]
    first(arg)
    white, more = boolean_test(check[1], high)
    require(op == "Le" and hi == {"Const": small(13)} and not more, "carriage return")
    space(white)
    test = some[2]["kind"]["Switch"]
    data = test["data"]
    first(data["scrutinee"]["Value"])
    require(data["branches"] == [[small(32), 0]] and data["fallback"] == 1, "space")
    white, normal = map(sequence, test["branches"])
    require(not normal, "non-space")
    space(white)
    return some, none


def trivia_suffix(c, step):
    source, src = ref_to(step[3], "Shared")
    receiver, value = projection(src, "Deref")["kind"]["Projection"]
    state = projection(receiver, "Deref")
    lexer = declared(c, "type_decls", "syntax::token::Lexer")
    require(local(state) == 1 and value == {"Field": [None, 0]} and local(source) == 4 and
            [f["name"] for f in lexer["kind"]["Struct"]] == ["source", "offset", "line", "column"],
            "trivia lexer")
    for index, slot in ((6, 6), (29, 19)):
        dest, proj = copied(step[index])
        require(local(dest) == slot and projection(projection(proj, {"Field": [None, 1]}), "Deref") == state,
                "trivia offset")
    dest, expr = step[7]["kind"]["Assign"]
    kind, fields = expr["Aggregate"]
    require(local(dest) == 5 and name(c["type_decls"][kind["Adt"][0]["id"]]) == "core::ops::range::RangeFrom"
            and fields == [{"Move": step[6]["kind"]["Assign"][0]}], "trivia suffix")
    sliced = invoke(c, step[9], "core::str::traits::index", 3, [4, 5])
    rest, place = ref_to(step[12], "Shared")
    require(local(rest) == 2 and projection(place, "Deref") == sliced, "trivia rest")
    src, place = ref_to(step[18], "Shared")
    require(local(src) == 10 and projection(place, "Deref") == rest, "trivia bytes")
    data = invoke(c, step[19], "core::str::as_bytes", 9, [10])
    src, place = ref_to(step[20], "Shared")
    require(local(src) == 8 and projection(place, "Deref") == data, "trivia slice")
    byte = invoke(c, step[22], "core::slice::first", 7, [8])
    return rest, no_spaces(c, step, byte)


def starts_with(c, rest, borrow, invoke_at, expected):
    src, place = ref_to(borrow, "Shared")
    step, f, method = call(c, invoke_at, "core::str::starts_with")
    require(projection(place, "Deref") == rest and step["call"]["args"] == [{"Move": src}, expected],
            "prefix check")
    witness, = f["generics"]["trait_refs"]
    instance = witness["skip_binder"]["Untagged"]
    ref = instance["trait_decl_ref"]
    impl = c["trait_impls"][instance["kind"]["TraitImpl"]["id"]]
    clause, = method["generics"]["trait_clauses"]
    require(name(c["trait_decls"][ref["id"]]) == "core::str::pattern::Pattern" and
            clause["trait_"]["skip_binder"]["id"] == ref["id"] and
            name(impl) == "core::str::pattern" and method["body"] == "Opaque" and
            ref["generics"]["types"] == f["generics"]["types"], "prefix pattern")
    f["generics"]["trait_refs"] = []
    return step["dest"], method


def prefix(c, stmt, text):
    value, place = ref_to(stmt, "Shared")
    global_item = c["global_decls"][place["kind"]["Global"]["id"]]
    require(global_item["value"]["Untagged"]["kind"] == {"Str": text}, text + " prefix")
    return {"Move": value}


def trivia_end(c, step, rest, bom):
    flag, eq = step[30]["kind"]["Assign"]
    require(eq == {"BinaryOp": ["Eq", {"Move": step[29]["kind"]["Assign"][0]}, constant(0)["Use"][0]]},
            "start offset")
    start, later = boolean_test(step[31], flag)
    require(len(start) == 6 and [s["kind"] for s in later] == [{"StorageDead": 19}], "initial suffix")
    flag, pattern = starts_with(c, rest, start[3], start[4], {"Const": bom})
    consume, ordinary = boolean_test(start[5], flag)
    require(len(consume) == 12 and consume[-1]["kind"] == {"Continue": 0} and
            [s["kind"] for s in ordinary] == [{"StorageDead": 21}], "BOM path")
    call(c, consume[4], "feelite::syntax::token::advance")
    reject(consume)
    block, method = starts_with(c, rest, step[36], step[39], prefix(c, step[38], "/*"))
    flag, src = copied(step[43])
    yes, line = boolean_test(step[44], flag)
    require(method is pattern and src == block and not yes and len(line) == 8, "block comment")
    flag, method = starts_with(c, rest, line[2], line[5], prefix(c, line[4], "//"))
    yes, done = boolean_test(line[6], flag)
    require(method is pattern and not yes and len(done) == 25 and done[-1]["kind"] == "Return" and
            line[-1]["kind"] == {"StorageDead": 28}, "line comment")
    target, rhs = done[3]["kind"]["Assign"]
    ty, values = rhs["Aggregate"]
    result, tag, _ = ty["Adt"]
    require(local(target) == 0 and name(c["type_decls"][result["id"]]) == "core::result::Result" and
            tag == 0 and values == [{"Move": done[2]["kind"]["Assign"][0]}], "trivia result")
    pattern["generics"]["trait_clauses"] = []


def lift_bom(decl, seq, bom):
    fields = decl["body"]["Structured"]["locals"]
    slots = fields["locals"]
    char = bom["Untagged"]["ty"]
    require(len(decl["signature"]["inputs"]) == fields["arg_count"] == 1 and
            all(v["index"] == i and not v["borrowck_constraints"] and v["drop_flag_for"] is None and
                v["name"] != "bom" for i, v in enumerate(slots)), "BOM argument")
    decl["signature"]["inputs"].append(char)
    fields["arg_count"] += 1
    for x in nodes(seq):
        for key in ("StorageDead", "StorageLive", "Local"):
            if key in x and x[key] >= 2:
                x[key] += 1
    for v in slots[2:]:
        v["index"] += 1
    slots.insert(2, dict(slots[1], index=2, name="bom", ty=char, mutable=False))
    uses = [x for x in nodes(seq) if x.get("Const") == bom]
    require(len(uses) == 2 and all(list(x) == ["Const"] for x in uses), "two initial BOM checks")
    for x in uses:
        x.pop("Const")
        x["Move"] = {"kind": {"Local": 2}, "ty": char}


def trivia(c):
    path = "syntax::token::skip_trivia"
    decl = declared(c, "fun_decls", path)
    seq = statements(decl)
    step = sequence(seq[9]["kind"]["Loop"])
    require(len(seq) == 34 and len(step) == 74 and step[-1]["kind"] == {"Continue": 0} and
            "Loop" in step[63]["kind"] and seq[-1]["kind"] == "Return", "trivia loop")
    rest, arms = trivia_suffix(c, step)
    bom = scalar("Char", {"Char": chr(65279)})
    trivia_end(c, step, rest, bom)
    ids = fresh_ids(c)
    suffix = step[25:45] + [dict(step[45], kind="UndefinedBehavior")]
    seq[9:] = step[:25]
    for arm in arms:
        arm.extend(clone(suffix, ids))
    lift_bom(decl, seq, bom)
    closures = [f for f in c["fun_decls"] if f and name(f) in
                ("feelite::" + path + "::call_once", "feelite::" + path + "::call_mut")]
    require(len(closures) == 2, "excluded trivia closures")
    for f in closures:
        f["body"] = "Opaque"
    trim_patterns(c, closures, keep_starts_with=True)


def read(c):
    path = "syntax::token::read"
    f = declared(c, "fun_decls", path)
    seq = statements(f)
    fields = f["body"]["Structured"]["locals"]
    slots = fields["locals"]
    inputs = f["signature"]["inputs"]
    receiver, index = inputs
    category = declared(c, "type_decls", "syntax::token::CompileTokens")
    elem = declared(c, "type_decls", "syntax::token::Token")

    def ref(ty, item, regions):
        life, value, mode = ty["Untagged"]["Ref"]
        adt = value["Untagged"]["Adt"]
        nested, = adt["generics"]["regions"]
        require(adt["id"] == item["def_id"] and mode == "Shared" and
                [life, nested] == [{"Var": {"Free": r}} for r in regions], "read lifetime pair")
        return life, nested

    ref(receiver, category, (1, 0))
    require(len(seq) == 29 and seq[-1]["kind"] == "Return" and fields["arg_count"] == 2 and
            index == USIZE and [v["index"] for v in slots] == list(range(11)) and
            [v["name"] for v in slots[1:3]] == ["self", "index"] and
            all(not v["borrowck_constraints"] and v["drop_flag_for"] is None for v in slots) and
            [v["name"] for v in category["kind"]["Struct"]] == ["tokens", "text"], "read locals")
    lifetime(seq, [0, 3, 4, 5, 6, 7, 8, 9, 10], [7, 8, 5, 10, 9, 4, 6, 3, 2, 1], [])
    dest, base = ref_to(seq[6], "Shared")
    table = projection(base, {"Field": [None, 0]})
    require(local(dest) == 7 and local(projection(table, "Deref")) == 1, "read table")
    vec = invoke(c, seq[7], "alloc::vec::deref", 6, [7])
    arg, data = ref_to(seq[8], "Shared")
    at, cursor = copied(seq[11])
    require(projection(data, "Deref") == vec and local(arg) == 5 and local(at) == 8 and local(cursor) == 2,
            "token lookup")
    invoke(c, seq[12], "core::slice::get", 4, [5, 8])
    other, source = ref_to(seq[17], "Shared")
    target, value = seq[18]["kind"]["Assign"]
    ty, args = value["Aggregate"]
    key, case, field = ty["Adt"]
    closure = c["type_decls"][key["id"]]
    require(projection(source, "Deref") == projection(table, "Deref") and
            all(base["ty"]["Untagged"]["Adt"]["id"] == category["def_id"] for base in (source, table)) and
            local(other) == 10 and local(target) == 9 and args == [{"Move": other}] and
            case is None and field is None and name(closure) == name(f) and
            closure["item_meta"]["name"][-1] == {"Builtin": ["Closure", 0]}, "fallback receiver")
    token = invoke(c, seq[20], "core::option::unwrap_or_else", 3, [4, 9])
    result, returned = copied(seq[23])
    require(local(result) == 0 and projection(returned, "Deref") == token, "read result")

    callback = declared(c, "fun_decls", path + "::call_once")
    arg = callback["signature"]["inputs"][0]["Untagged"]["Adt"]
    require(arg["id"] == key["id"] and len(closure["generics"]["regions"]) == 6 and
            arg["generics"]["regions"] == [{"Var": {"Free": i}} for i in range(6)], "fallback parameter")
    captured, = closure["kind"]["Struct"]
    outer, inner = ref(captured["ty"], category, (4, 5))
    region, text = ref(callback["signature"]["output"], elem, (2, 3))
    links = [v["skip_binder"] for v in callback["generics"]["outlives"]]
    require(links == [[inner, outer], [text, region]], "fallback outlives")
    body = statements(callback)
    dest, source_field = ref_to(body[6], "Shared")
    borrowed = projection(projection(source_field, {"Field": [None, 0]}), "Deref")
    require(len(body) == 26 and local(dest) == 7 and local(projection(borrowed, {"Field": [None, 0]})) == 1,
            "fallback table")
    vec = invoke(c, body[7], "alloc::vec::deref", 6, [7])
    arg, data = ref_to(body[8], "Shared")
    require(local(arg) == 5 and projection(data, "Deref") == vec, "fallback slice")
    invoke(c, body[10], "core::slice::last", 4, [5])
    last = invoke(c, body[16], "core::option::expect", 3, [4, 8])
    target, item = ref_to(body[17], "Shared")
    require(local(target) == 0 and projection(item, "Deref") == last, "fallback result")

    inputs.append(deepcopy(receiver))
    fields["arg_count"] += 1
    for x in nodes(seq):
        for k in ("StorageLive", "StorageDead", "Local"):
            if x.get(k, -1) >= 3:
                x[k] += 1
    for v in slots[3:]:
        v["index"] += 1
    slots.insert(3, dict(slots[1], index=3, name="other"))
    projection(source, "Deref")["kind"]["Local"] = 3
    seq.insert(-1, dict(seq[-1], id=next(fresh_ids(c)), kind={"StorageDead": 3}))
    outer.update(deepcopy(region))
    inner.update(deepcopy(text))


if __name__ == "__main__":
    src, dst = map(Path, sys.argv[1:])
    data = json.loads(src.read_text())
    prepare = {"LiteralProbe": bare, "AtomProbe": number, "CursorProbe": cursor,
               "LexerProbe": lexer, "ExponentProbe": exponent, "ScanProbe": scan,
               "TriviaProbe": trivia, "ReadProbe": read}
    prepare[src.stem](data["translated"])
    dst.write_text(json.dumps(data))
