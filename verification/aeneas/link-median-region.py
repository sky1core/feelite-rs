# SPDX-License-Identifier: Apache-2.0
import json
import re
import sys
from pathlib import Path

from syntax_llbc import declared, fresh_ids, function_items, name, require


DECIMAL = "feelite_decnum::fixed_exact::normalized::ExactDecimalRef"
NUMBER = "feelite::number::Number"


def check_regions(mir, function, closure, inputs, result):
    signature, = re.findall(r"^fn eval::builtin_aggregate::" + re.escape(function + "::" + closure)
                            + r"\(.*fn\(" + inputs + r"\) -> " + result + r" upvar_tys=.*\) -> "
                            + result + r" \{$", mir, re.M)
    source, target, = re.findall(r"^\| where '\?(\d+): '\?(\d+)$", mir, re.M)[0]
    require(len(re.findall(r"^\| where ", mir, re.M)) == 1, "single MIR lifetime bound")
    edges = set(re.findall(r"^\| '\?(\d+): '\?(\d+) due to BoringNoLocation at All\(", mir, re.M))
    start, *returns = signature
    for a, b in [(source, start), *((target, r) for r in returns)]:
        require((a, b) in edges and (b, a) in edges, "MIR lifetime bound connects input and output")


def shared(ty):
    region, value, kind = ty["Untagged"]["Ref"]
    require(kind == "Shared", "shared median reference")
    return region, value


def closure_call(c, function, path, method):
    suffix = [{"Builtin": ["Closure", i]} for i in path]
    def receiver(fn):
        ty = fn["signature"]["inputs"][0]["Untagged"]
        if method == "call_mut":
            _, capture, borrow = ty["Ref"]
            require(borrow == "Mut", "mutable projection receiver")
            ty = capture["Untagged"]
        return ty["Adt"]

    fn, = (fn for fn in c["fun_decls"] if fn and name(fn) == function + "::" + method
           and c["type_decls"][receiver(fn)["id"]]["item_meta"]["name"][4:] == suffix)
    capture = receiver(fn)
    args = fn["signature"]["inputs"][1]["Untagged"]["Adt"]
    closure = c["type_decls"][capture["id"]]
    require(args["builtin"] == "Tuple", "median closure arguments")
    return fn, capture["generics"]["regions"], closure["kind"]["Struct"], args["generics"]["types"]


def add_bound(fn, regions, source, target, existing):
    require(regions == [{"Var": {"Free": i}} for i in range(len(regions))]
            and source in regions and target in regions and source != target, "median closure regions")
    bounds = [{"regions": [], "outlives": [], "skip_binder": list(pair)} for pair in existing]
    require(fn["generics"]["outlives"] == bounds, "previous median closure bounds")
    fn["generics"]["outlives"].append({"regions": [], "outlives": [], "skip_binder": [source, target]})


def operand_projection(c, mir_dir, function, path, method, source_type=NUMBER):
    closures = ["{closure#%s}" % i for i in path]
    file, = mir_dir.glob(f"feelite.eval-builtin_aggregate-{function}-{'-'.join(closures)}.*.nll.*.mir")
    check_regions(file.read_text(), function, "::".join(closures),
                  r"\(&'\?(\d+) " + re.escape(source_type.removeprefix("feelite::")) + r",\)",
                  r"feelite_decnum::fixed_exact::ExactDecimalRef<'\?(\d+)>")
    fn, regions, fields, args = closure_call(c, f"feelite::eval::builtin_aggregate::{function}", path, method)
    arg, = args
    source, referent = shared(arg)
    out = fn["signature"]["output"]["Untagged"]["Adt"]
    target, = out["generics"]["regions"]
    require(not fields and name(c["type_decls"][referent["Untagged"]["Adt"]["id"]]) == source_type
            and name(c["type_decls"][out["id"]]) == DECIMAL, "stateless operand projection")
    bounds = []
    if method == "call_mut":
        receiver, = [r for r in fn["generics"]["regions"] if r["index"] == len(regions)]
        local = {"Var": {"Free": receiver["index"]}}
        bounds = [(region, local) for region in regions]
        if function == "aggregate_sum":
            bounds.append(({"Llo": {"Untagged": {"TypeVar": {"Free": 0}}}}, local))
    add_bound(fn, regions, source, target, bounds)


def connect(c, mir_dir):
    for method in ("call_mut", "call_once"):
        operand_projection(c, mir_dir, "median_pair", [0], method, "feelite::value::Value")

    reader = declared(c, "fun_decls", "value::as_number")
    require("Structured" in reader["body"], "number projection body")
    stddev = declared(c, "fun_decls", "eval::builtin_aggregate::stddev")
    ctor = declared(c, "fun_decls", "value::Value::Number")
    require(ctor["src"] == "AdtConstructor", "number variant constructor")
    function_items(c, [(stddev, {ctor["def_id"]: 1})], fresh_ids(c), ctor["def_id"])



if __name__ == "__main__":
    source, dest, mir_dir = map(Path, sys.argv[1:4])
    model = json.loads(source.read_bytes())
    if sys.argv[4:] == ["aggregate"]:
        operand_projection(model["translated"], mir_dir, "product", [0, 0], "call_once")
        operand_projection(model["translated"], mir_dir, "aggregate_sum", [0], "call_mut")
        operand_projection(model["translated"], mir_dir, "aggregate_sum", [0], "call_once")
    else:
        require(not sys.argv[4:], "median region arguments")
        connect(model["translated"], mir_dir)
    dest.write_text(json.dumps(model))
