# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
import sys

from aeneas_declarations import regenerated_models
from aeneas_declarations import arrow_type, declarations, statements

here = regenerated_models(__file__)
source, stage, output = map(Path, sys.argv[1:])
probe = source.read_text()
original = stage.read_text()
parts = declarations(probe)
calls = statements(probe)
staged = statements(original)
division = statements(source_path(here, "DivisionProbe.lean").read_text())
callees = statements(source_path(here, "RoundedPowerCallees.lean").read_text())
ordering = statements(source_path(here, "MeanQuotientCalculate.lean").read_text())
sub = statements(source_path(here, "PowerSubtractProbe.lean").read_text())


def replace(s, a, b, n=1):
    if s.count(a) != n:
        raise ValueError(f"Expected {n} occurrences of {a!r}")
    return s.replace(a, b)


def check(name, actual, expected):
    if actual.split() != expected.split():
        raise ValueError(f"Incompatible declaration in reciprocal probe: {name}")


div = "rounded_power.divide_digits"
double = "rounded_power.double_digits"
target = "rounded_power.reciprocal_endpoint"
subtract = "rounded_power.subtract_residue"
equal_width = "radix_carry.combine_equal_width"
check(target, staged[target], f"axiom {target} : " + arrow_type(target, calls[target]))
check(subtract, calls[subtract], f"axiom {subtract} : " + arrow_type(subtract, sub[subtract]))
check(equal_width, calls[equal_width], f"axiom {equal_width} : " + arrow_type(equal_width, division[equal_width]))
add = "Uint256.add_with_status"
check(add, calls[add], staged[add])
for name in ("Uint256", "Uint256.cmp_mag", "round.half_even_increment",
             "payload.compare_equal_width", "radix_carry.LimbOp", "radix_carry.combine", "radix_carry.multiply_add",
             "radix_carry.multiply_add_loop", "radix_carry.multiply_add_loop.body"):
    check(name, calls[name], division[name])
for name in ("rounded_power.Bound", "rounded_power.Bound.prefix", "rounded_power.RoundedEndpoint",
             "rounded_power.ZERO", "Uint256"):
    check(name, calls[name], staged[name])
functions = [div + "_loop0_loop0.body", div + "_loop0_loop0", div + "_loop0.body",
             div + "_loop0", div, double + "_loop.body", double + "_loop", double, target]
for name, text in calls.items():
    if name in functions:
        if not text.startswith("def "):
            raise ValueError(f"Expected an extracted body for {name}")
    elif name == "core.cmp.Ordering.is_lt":
        check(name, text, sub[name])
    elif name in ("core.cmp.Ordering.is_eq", "core.cmp.Ordering.is_gt"):
        check(name, text, ordering[name])
    elif name in callees:
        check(name, text, callees[name])
    elif name == "Shared0A.Insts.CoreCmpOrd":
        extra = "  min := core.cmp.Ord.min.trait_default (Shared0A.Insts.CoreCmpOrd OrdInst)"
        check(name, text, replace(replace(staged[name], extra, ""), "impl_def", "def"))
    elif name not in (equal_width, subtract):
        owner = division if name in division and text.split() == division[name].split() else staged
        check(name, text, owner[name])
body = "\n\n".join(parts[k] for k in functions)
for name, count in {
        "core.cmp.Ordering.is_lt": 1, "core.cmp.Ordering.is_gt": 1, "core.cmp.Ordering.is_eq": 1,
        "core.slice.Slice.copy_within": 1,
        "core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds": 1, "Uint256.cmp_mag": 3,
        "Uint256.add_with_status": 1, "round.half_even_increment": 1, subtract: 1,
        "rounded_power.residue_order": 2, "rounded_power.append_bounded": 1}.items():
    body = replace(body, name, "_root_.feelite_decnum." + name, count)
linked = replace(original, declarations(original)[target], body)
output.write_text(replace(linked, "import PowerAssignProbe\n",
                          "import PowerAssignProbe\nimport PowerSubtractProbe\n"))
