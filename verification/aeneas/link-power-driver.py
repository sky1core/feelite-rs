# SPDX-License-Identifier: Apache-2.0
"""usage: link-power-driver.py CORE_PROBE PRECISION_PROBE NUMBER_DOMAIN_PROBE OUTPUT

Copies the declarations named below out of two Aeneas outputs whose source line spans are
dropped. Every other declaration of the two outputs must be the same declaration of
NUMBER_DOMAIN_PROBE, which OUTPUT imports, with the exceptions named below.
"""
from pathlib import Path
import re
import sys

from aeneas_declarations import declarations, statement, opaque_product

CORE = [
    "Usize.Insts.CoreConvertTryFromU128TryFromIntError.try_from",
    "core.iter.traits.exact_size.ExactSizeIterator.len.default",
    "core.ops.range.RangeUsize.Insts.CoreIterTraitsExact_sizeExactSizeIteratorUsize",
    "core.num.U32.ilog2",
    "core.num.Usize.saturating_mul",
    "feelite_decnum.positive_decimal.PositiveDecimal.get",
    "feelite_decnum.rounded_power.PowerPrecision.get",
    "feelite_decnum.rounded_power.integer_power_stage_bound",
    "eval.numeric.PowerOperands.stage_bound",
    "eval.wide_work_units",
]
PRECISION = [
    "rounded_power.PowerPrecision.INITIAL",
    "rounded_power.PowerPrecision.doubled",
]
# Without a body in the core output, with its body in NumberDomainProbe. The two signatures are
# not compared: Lean checks the copied callers against the declaration of NumberDomainProbe.
BODY_IN_DOMAIN = ["core.option.Option.map_or"]
# In the core output only. No copied declaration refers to it.
NOT_IN_DOMAIN = ["core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT.len"]

core_path, precision_path, domain_path, out_path = map(Path, sys.argv[1:5])
core = declarations(core_path.read_text())
precision = declarations(precision_path.read_text())
domain = declarations(domain_path.read_text())

for name in CORE + PRECISION:
    if name in domain or "feelite_decnum." + name in domain:
        raise ValueError(f"NumberDomainProbe already declares {name}")
for name in CORE:
    if name not in core:
        raise ValueError(f"missing declaration: {name}")
    if opaque_product(core[name]):
        raise ValueError(f"Extracted power driver callee has no body: {name}")
for name in PRECISION:
    if name not in precision:
        raise ValueError(f"missing declaration: {name}")
    if opaque_product(precision[name]):
        raise ValueError(f"Extracted precision callee has no body: {name}")
for name in BODY_IN_DOMAIN + NOT_IN_DOMAIN:
    if name not in core:
        raise ValueError(f"missing declaration: {name}")
    if opaque_product(core[name]):
        raise ValueError(f"Extracted power driver callee has no body: {name}")
for name, block in core.items():
    if name in CORE:
        continue
    if name in NOT_IN_DOMAIN:
        if name in domain:
            raise ValueError(f"NumberDomainProbe declares {name}")
    elif name in BODY_IN_DOMAIN:
        if not statement(block).startswith("axiom") or not statement(domain[name]).startswith("def"):
            raise ValueError(f"expected a body only in NumberDomainProbe: {name}")
    elif domain.get(name) != block:
        raise ValueError(f"declaration differs from NumberDomainProbe: {name}")
for name, block in precision.items():
    if name in PRECISION:
        continue
    # The precision probe extracts `feelite-decnum` itself, where the names of the crate have
    # no `feelite_decnum.` prefix.
    there = domain.get("feelite_decnum." + name)
    here = statement(block)
    for other in precision:
        here = re.sub(r"(?<![\w.])" + re.escape(other) + r"(?![\w])", "feelite_decnum." + other, here)
    if there is None or statement(there) != here:
        raise ValueError(f"declaration differs from NumberDomainProbe: {name}")

out = ["import NumberDomainProbe\n\nopen Aeneas Aeneas.Std Result ControlFlow Error\n\n"
       "set_option linter.unusedVariables false\n\nnoncomputable section\n\nnamespace feelite\n\n"]
out += [core[name] + "\n\n" for name in CORE]
out.append("namespace feelite_decnum\n\n")
out += [precision[name] + "\n\n" for name in PRECISION]
out.append("end feelite_decnum\n\nend feelite\n")
out_path.write_text("".join(out))
