# SPDX-License-Identifier: Apache-2.0
from copy import deepcopy
import json
import sys
from pathlib import Path

from syntax_llbc import (boolean_test, call, clone, copied, fresh_ids, invoke, local, moved,
                         name, nodes, projection, ref_to, require, sequence, statements, variants)


RUNS = "feelite::eval::builtin_aggregate::numeric_runs"
SOURCE = "core::iter::sources::from_fn::"
ITERATOR = "core::iter::traits::iterator::Iterator::"


def adt(c, ty, path):
    data = ty["Untagged"]["Adt"]
    require(name(c["type_decls"][data["id"]]) == path, path)
    return data


def free(i):
    return {"Var": {"Free": i}}


def shared_numbers(c, ty, i):
    outer, slice_ty, borrow = ty["Untagged"]["Ref"]
    item, length = slice_ty["Untagged"]["Slice"]
    inner, number, access = item["Untagged"]["Ref"]
    require(borrow == access == "Shared" and length is None and outer == free(i)
            and inner == free(i + 1), "numeric_runs slice lifetimes")
    adt(c, number, "feelite::number::Number")
    return number


def shared_result(c, fun, number):
    option = adt(c, fun["signature"]["output"], "core::option::Option")
    item, = option["generics"]["types"]
    pair = item["Untagged"]["Adt"]
    first, count = pair["generics"]["types"]
    lifetime, ty, kind = first["Untagged"]["Ref"]
    require(pair["builtin"] == "Tuple" and kind == "Shared" and ty == number and lifetime == free(2)
            and count["Untagged"]["Scalar"] == {"Integer": {"Unsigned": "Usize"}},
            "run yields the stored number reference and a usize")
    return lifetime


def generator(c, stmt, symbol, closure, method):
    _, ref, _ = call(c, stmt, SOURCE + symbol)
    gen = ref["generics"]
    item, capture = gen["types"]
    borrowed, = [v for v in nodes(item) if "Body" in v]
    ty = capture["Untagged"]["Adt"]
    witness, = gen["trait_refs"]
    impl = witness["skip_binder"]["Untagged"]["kind"]["TraitImpl"]
    require(ty["id"] == closure and ty["generics"] == impl["generics"]
            and ty["generics"]["regions"][2] == borrowed
            and impl["id"] == method["src"]["TraitImpl"]["impl_ref"]["id"]
            and [m["skip_binder"]["id"] for m in c["trait_impls"][impl["id"]]["methods"]]
            == [method["def_id"]], "FromFn uses the numeric_runs FnMut")


def arms(c, stmt, place, path, tags):
    switch = stmt["kind"]["Switch"]
    data = switch["data"]
    operand, ty, cases = variants(c, data, path)
    require(cases == tags and operand == place and data["fallback"] is None and
            [(v["Untagged"]["kind"]["Discriminant"], i) for v, i in data["branches"]]
            == [([ty, 0], 0), ([ty, 1], 1)], "mode " + path + " arms")
    left, right = switch["branches"]
    return sequence(left), sequence(right)


def kinds(seq):
    return [s["kind"] for s in seq]


def borrow(stmt, kind, to, origin, *fields):
    dest, src = ref_to(stmt, kind)
    for field in reversed(fields):
        src = projection(src, field)
    require(local(dest) == to and local(src) == origin, "mode " + kind + " borrow")


def copy(stmt, to, origin, *fields):
    dest, src = copied(stmt)
    for field in reversed(fields):
        src = projection(src, field)
    require(local(dest) == to and local(src) == origin, "mode copy")


def aggregate(stmt, result, args, variant=None):
    dest, expr = stmt["kind"]["Assign"]
    kind, values = expr["Aggregate"]
    require(local(dest) == result and kind["Adt"][1] == variant
            and [local(arg["Move"]) for arg in values] == args, "mode aggregate")


def check_capture(c, fun, closure, method):
    seq = statements(fun)
    require(len(seq) == 11 and kinds(seq[7:]) == [{"StorageDead": i} for i in (3, 2, 1)] + ["Return"],
            "numeric_runs returns from_fn")
    copy(seq[2], 2, 1)
    dest, rhs = seq[5]["kind"]["Assign"]
    (ty, variant, _), (field,) = rhs["Aggregate"][0]["Adt"], rhs["Aggregate"][1]
    require(local(dest) == 3 and ty["id"] == closure and variant is None and
            local(field["Copy"][0]) == 2, "capture rest from input")
    invoke(c, seq[6], SOURCE + "from_fn", 0, [3])
    generator(c, seq[6], "from_fn", closure, method)


def check_step(c, method, once):
    wrap = statements(once)
    require(len(wrap) == 8 and wrap[-1]["kind"] == "Return", "FnOnce wrapper")
    borrow(wrap[2], "Mut", 3, 1)
    invoke(c, wrap[3], RUNS + "::call_mut", 0, [3, 2])
    require(call(c, wrap[3], RUNS + "::call_mut")[2] is method, "FnOnce forwards to FnMut")
    seq = statements(method)
    require(len(seq) == 80 and seq[-1]["kind"] == "Return", "numeric_runs reader")
    captured = {"Field": [None, 0]}
    borrow(seq[6], "Shared", 8, 1, "Deref", captured, "Deref")
    invoke(c, seq[7], "core::slice::split_first", 7, [8])
    flow = invoke(c, seq[9], "core::option::branch", 6, [7])
    present, empty = arms(c, seq[11], flow, "core::ops::control_flow::ControlFlow", ["Continue", "Break"])
    require(not present and len(empty) == 13 and empty[-1]["kind"] == "Return", "split_first exit")
    invoke(c, empty[4], "core::option::from_residual", 0, [10])
    copy(seq[13], 11, 6, {"Field": [0, 0]})
    copy(seq[14], 5, 11)
    copy(seq[17], 3, 5, captured, "Deref")
    copy(seq[19], 4, 5, {"Field": [None, 1]})
    borrow(seq[27], "Shared", 16, 4, "Deref")
    invoke(c, seq[28], "core::slice::iter", 15, [16])
    borrow(seq[32], "Shared", 18, 3, "Deref")
    aggregate(seq[33], 17, [18])
    invoke(c, seq[35], ITERATOR + "take_while", 14, [15, 17])
    invoke(c, seq[38], ITERATOR + "count", 13, [14])
    dest, expr = seq[40]["kind"]["Assign"]
    op, one, tail = expr["BinaryOp"]
    require(local(dest) == 19 and op == {"Add": "Panic"}
            and one["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"] == ["Usize", "1"]
            and local(tail["Copy"][0]) == 13, "first plus matching tail")
    moved(seq[41], 12, 19)
    borrow(seq[48], "Shared", 23, 1, "Deref", captured, "Deref")
    copy(seq[51], 25, 12)
    aggregate(seq[52], 24, [25])
    invoke(c, seq[54], "core::slice::index::index", 22, [23, 24])
    borrow(seq[57], "Shared", 21, 22, "Deref")
    borrow(seq[58], "Shared", 20, 21, "Deref")
    dest, rhs = seq[59]["kind"]["Assign"]
    require(local(projection(projection(dest, captured), "Deref")) == 1 and
            local(rhs["Use"][0]["Move"]) == 20, "suffix stored in rest")
    copy(seq[65], 27, 3)
    copy(seq[67], 28, 12)
    aggregate(seq[68], 26, [27, 28])
    aggregate(seq[71], 0, [26], 1)


def link_lifetimes(c, fun):
    source, = fun["signature"]["inputs"]
    number = shared_numbers(c, source, 0)
    output = adt(c, fun["signature"]["output"], SOURCE + "FromFn")
    capture, = output["generics"]["types"]
    closure = adt(c, capture, RUNS)
    decl = c["type_decls"][closure["id"]]
    rest, = decl["kind"]["Struct"]
    regions = closure["generics"]["regions"]
    require(len(decl["generics"]["regions"]) == 5 and
            regions == ["Erased", "Erased", free(1), free(0), free(1)]
            and shared_numbers(c, rest["ty"], 3) == number, "numeric_runs closure lifetimes")

    def method(suffix):
        f, = (f for f in c["fun_decls"] if f and name(f) == RUNS + "::" + suffix
              and len(f["item_meta"]["name"]) == 6)
        return f

    step, once = method("call_mut"), method("call_once")
    instance = step["signature"]["inputs"][0]["Untagged"]["Ref"][1]
    ty = adt(c, instance, RUNS)
    require(ty["id"] == closure["id"] and ty["generics"]["regions"] == [free(i) for i in range(5)]
            and once["signature"]["inputs"][0] == instance, "same closure")
    check_capture(c, fun, closure["id"], step)
    check_step(c, step, once)
    for f in (step, once):
        shared_result(c, f, number).update(free(4))
    regions[:2] = regions[3:]
    return closure["id"], step


def dead(*indices):
    return [{"StorageDead": i} for i in indices]


def drops(seq):
    return [(local(s["kind"]["Drop"]["place"]), s["kind"]["Drop"]["kind"]) for s in seq
            if "Drop" in s["kind"]]


def check_loop(c, fun, closure, method):
    seq = statements(fun)
    require(len(seq) == 66 and seq[0]["kind"] == {"StorageLive": 0} and
            kinds(seq[36:40]) == dead(18, 16, 15, 12) and
            kinds(seq[59:]) == dead(11, 5, 4, 3, 2, 1) + ["Return"], "mode entry and return")
    invoke(c, seq[2], "feelite::iteration::iteration_output::new", 4, [])
    require(kinds(sequence(seq[2]["kind"]["Call"]["on_unwind"])) ==
            dead(3, 2, 1) + ["UnwindResume"], "mode call unwind")
    for i, dest, slot in ((9, 9, 8), (28, 14, 13)):
        borrow(seq[i], "Shared", dest, 1, "Deref")
        source = seq[i]["kind"]["Assign"][1]["Ref"]
        require(local(projection(source["ptr_metadata"]["Read"], "PtrMetadata")) == 1,
                "complete order slice")
        invoke(c, seq[i + 1], RUNS, slot, [dest])
    invoke(c, seq[14], ITERATOR + "map", 7, [8, 10])
    invoke(c, seq[17], ITERATOR + "max", 6, [7])
    default, _, _ = call(c, seq[19], "core::option::unwrap_or")
    some, zero = default["call"]["args"]
    require(local(default["dest"]) == 5 and local(some["Move"]) == 6 and
            zero["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"] == ["Usize", "0"], "empty maximum")
    invoke(c, seq[23], "alloc::vec::new", 11, [])
    invoke(c, seq[31], "core::iter::traits::collect::into_iter", 12, [13])
    moved(seq[34], 15, 12)
    loop = sequence(seq[35]["kind"]["Loop"])
    require(len(loop) == 25 and kinds(loop[19:]) == dead(21, 20, 19, 18, 16) + [{"Continue": 0}],
            "mode continue")
    borrow(loop[3], "Mut", 18, 15)
    borrow(loop[4], "TwoPhaseMut", 17, 18, "Deref")
    item = invoke(c, loop[5], SOURCE + "next", 16, [17])
    generator(c, loop[5], "next", closure, method)
    done, more = arms(c, loop[7], item, "core::option::Option", ["None", "Some"])
    require(kinds(done) == [{"Break": 0}] and not more, "only None breaks")
    copy(loop[9], 19, 16, {"Field": [1, 0]}, {"Field": [None, 0]})
    copy(loop[11], 20, 16, {"Field": [1, 0]}, {"Field": [None, 1]})
    copy(loop[14], 22, 20)
    copy(loop[16], 23, 5)
    cond, expr = loop[17]["kind"]["Assign"]
    op, lhs, rhs = expr["BinaryOp"]
    require(local(cond) == 21 and op == "Eq" and local(lhs["Move"]) == 22 and local(rhs["Move"]) == 23,
            "count equals maximum")
    take, skip = boolean_test(loop[18], cond)
    require(len(take) == 55 and kinds(skip) == dead(23, 22), "mode selection")
    borrow(take[5], "Shared", 26, 19, "Deref")
    invoke(c, take[6], "feelite::number::clone", 25, [26])
    aggregate(take[8], 24, [25], 2)
    borrow(take[16], "TwoPhaseMut", 30, 4)
    borrow(take[19], "Shared", 32, 24)
    borrow(take[20], "Shared", 31, 32, "Deref")
    invoke(c, take[21], "feelite::iteration::iteration_output::check_value", 29, [30, 31])
    borrow(take[26], "Shared", 34, 3)
    borrow(take[28], "Shared", 35, 2, "Deref")
    aggregate(take[29], 33, [34, 35])
    invoke(c, take[32], "core::result::map_err", 28, [29, 33])
    result = invoke(c, take[35], "core::result::branch", 27, [28])
    ok, err = arms(c, take[37], result, "core::ops::control_flow::ControlFlow", ["Continue", "Break"])
    require(not ok and len(err) == 28 and kinds(err[-7:]) == dead(11, 5, 4, 3, 2, 1) + ["Return"]
            and drops(err) == [(i, "Conditional") for i in (36, 27, 24, 11)], "mode early return")
    invoke(c, err[4], "core::result::from_residual", 0, [37])
    borrow(take[46], "TwoPhaseMut", 40, 11)
    moved(take[48], 41, 24)
    invoke(c, take[49], "alloc::vec::push", 39, [40, 41])
    moved(seq[43], 44, 11)
    borrow(seq[46], "Shared", 46, 4)
    invoke(c, seq[47], "feelite::iteration::iteration_output::collection_layout", 45, [46])
    invoke(c, seq[49], "feelite::value::with_layout", 43, [44, 45])
    aggregate(seq[52], 42, [43], 4)
    aggregate(seq[55], 0, [42], 0)
    require(drops(take) == [(i, "Conditional") for i in (25, 27, 24)] and
            drops(seq) == [(i, "Conditional") for i in (43, 42, 11)], "mode result drops")
    transfers = [s["kind"] for s in nodes(seq) if s.get("kind") == "Return" or
                 (isinstance(s.get("kind"), dict) and s["kind"].keys() & {"Break", "Continue", "Loop"})]
    require(transfers == [seq[35]["kind"], {"Break": 0}, "Return", {"Continue": 0}, "Return"],
            "mode control transfers")


def split(c, f, runs):
    seq = statements(f)
    loop = deepcopy(sequence(seq[35]["kind"]["Loop"]))
    work = deepcopy(f)
    functions = c["fun_decls"]
    work["def_id"] = len(functions)
    method = {"Ident": ["mode_next", 0]}
    work["item_meta"]["name"][-1] = method
    work["item_meta"]["source_text"] = None
    ident = {"Fun": work["def_id"]}
    for key in ("short_names", "item_names"):
        row, = (r for r in c[key] if r["key"] == {"Fun": f["def_id"]})
        c[key].append({"key": ident, "value": [*row["value"][:-1], method]})
    pos = c["ordered_decls"].index({"Fun": {"NonRec": f["def_id"]}})
    c["ordered_decls"].insert(pos, {"Fun": {"Rec": [work["def_id"]]}})
    functions.append(work)
    info = work["body"]["Structured"]["locals"]
    slots = info["locals"]
    args = [15, 2, 3, 4, 5, 11]
    sig = work["signature"]
    sig["inputs"] = [deepcopy(runs["signature"]["output"])] + sig["inputs"][1:] + [
        slots[i]["ty"] for i in (4, 5, 11)]
    iterator = adt(c, slots[15]["ty"], SOURCE + "FromFn")
    inner, = iterator["generics"]["types"]
    capture = adt(c, inner, RUNS)
    regions = capture["generics"]["regions"]
    require(len(regions) == 5 and all("Body" in r for r in regions), "mode iterator regions")

    def place(i):
        return {"kind": {"Local": i}, "ty": slots[i]["ty"]}

    def enter(origin):
        template = deepcopy(seq[2]["kind"]["Call"])
        call = template["call"]
        call["func"]["Regular"] = {"kind": ident, "generics": {
            "regions": regions[3:] + [slots[2]["ty"]["Untagged"]["Ref"][0]],
            "types": [], "const_generics": [], "trait_refs": []}}
        call["args"] = [{"Move": place(i)} for i in args]
        template["dest"] = place(0)
        return dict(origin, kind={"Call": template})

    done, _ = loop[7]["kind"]["Switch"]["branches"]
    done["statements"] = deepcopy(seq[36:])
    cleanup = seq[38:40] + seq[59:]
    ids = fresh_ids(c)
    part = clone(seq[:1] + loop[:-1] + [enter(loop[-1])] + cleanup, ids)
    kept = [0] + args + list(range(16, len(slots)))
    for block in nodes({"statements": part}):
        if "statements" in block:
            stmts = sequence(block)
            stmts[:] = [r for r in stmts if r["kind"] not in dead(1, 12)]
    for v in nodes(part):
        for key in ("StorageDead", "StorageLive", "Local"):
            if key in v:
                v[key] = kept.index(v[key])
    info["arg_count"] = len(args)
    info["locals"] = [dict(slots[i], index=j) for j, i in enumerate(kept)]
    work["body"]["Structured"]["body"]["statements"] = part
    seq[35:] = clone([enter(seq[35])] + cleanup, ids)


def prepare(c):
    runs, = (f for f in c["fun_decls"] if f and f["src"] == "Normal" and name(f) == RUNS)
    mode, = (f for f in c["fun_decls"] if f and f["src"] == "Normal" and
             name(f) == "feelite::eval::builtin_aggregate::mode")
    check_loop(c, mode, *link_lifetimes(c, runs))
    split(c, mode, runs)


if __name__ == "__main__":
    root = json.loads(Path(sys.argv[1]).read_bytes())
    prepare(root["translated"])
    Path(sys.argv[2]).write_text(json.dumps(root, separators=(",", ":")))
