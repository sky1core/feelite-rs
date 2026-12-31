# SPDX-License-Identifier: Apache-2.0
import hashlib
import json
import sys
from pathlib import Path

from syntax_llbc import (call, copied, invoke, local, moved, name, nodes, projection,
                         ref_to, require, sequence, statements, variants)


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


def prepare(c):
    runs, = (f for f in c["fun_decls"] if f and f["src"] == "Normal" and name(f) == RUNS)
    mode, = (f for f in c["fun_decls"] if f and f["src"] == "Normal" and
             name(f) == "feelite::eval::builtin_aggregate::mode")
    require(hashlib.sha256(mode["item_meta"]["source_text"].encode()).hexdigest() ==
            "c4601636e8b6d42e51f44ba884464003639906e941605bad1cf503b0545c75ad",
            "mode source")
    link_lifetimes(c, runs)


if __name__ == "__main__":
    root = json.loads(Path(sys.argv[1]).read_bytes())
    prepare(root["translated"])
    Path(sys.argv[2]).write_text(json.dumps(root, separators=(",", ":")))
