# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path

from aeneas_declarations import regenerated_models
from aeneas_declarations import declarations, opaque_product, statement

shared = declarations(source_path(regenerated_models(__file__), "MeanQuotientCalculate.lean").read_text())
calls = declarations(Path("PowerCallees.lean").read_text())
names = [
    "core.cmp.Ordering.is_eq",
    "core.cmp.Ordering.is_gt",
    "core.cmp.Ordering.then_with",
    "core.ops.range.Bound",
    "core.ops.range.RangeBounds",
    "core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.end_bound",
    "core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.start_bound",
    "core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds",
    "core.slice.Slice.copy_within",
    "rounded_power.ZERO",
    "rounded_power.append_bounded",
    "rounded_power.residue_order.closure",
    "rounded_power.residue_order.closure.Insts.CoreOpsFunctionFnOnceTupleOrdering.call_once",
    "rounded_power.residue_order.closure.Insts.CoreOpsFunctionFnOnceTupleOrdering",
    "rounded_power.residue_order",
]
out = ["import DivisionLimbQuotient\nimport MeanQuotientCalculate\n\nopen Aeneas Aeneas.Std Result ControlFlow Error\n\n"
       "noncomputable section\n\nnamespace feelite_decnum\n\n"]
for name in names:
    block = calls[name]
    if name in ("core.cmp.Ordering.is_eq", "core.cmp.Ordering.is_gt"):
        if block != shared[name].strip():
            raise ValueError(f"Different ordering method: {name}")
        continue
    if ((name.startswith("rounded_power.") and statement(block).split(None, 1)[0] != "def")
            or opaque_product(block)):
        raise ValueError(f"Extracted power callee has no body: {name}")
    out.append(block + "\n\n")
out.append("end feelite_decnum\n")
Path("PowerCalleesLinked.lean").write_text("".join(out))
