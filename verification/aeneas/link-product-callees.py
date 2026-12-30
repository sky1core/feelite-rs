# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path
import re

from aeneas_declarations import regenerated_models
from aeneas_declarations import declarations, opaque_product, statement


division = declarations(source_path(regenerated_models(__file__), "DivisionProbe.lean").read_text())
source = Path("ProductCallees.lean").read_text()
linter = "set_option linter.dupNamespace false\n"
if source.splitlines().count(linter.rstrip()) != 1:
    raise ValueError("Unexpected extracted namespace linter setting")
out = [
    "import DivisionProbe\n\nset_option linter.unusedVariables false\n" + linter + "\n"
    "open Aeneas Aeneas.Std Result ControlFlow Error\n\n"
    "noncomputable section\n\nnamespace feelite_decnum\n\n"
]
calls = declarations(source)
entry = "fixed_exact.product.fixed_product"
loop = entry + "_loop"
step = loop + ".body"
accumulate = "fixed_exact.product.accumulate"
for name, dependencies in (
    (entry, ("coreitertraitsiteratorIteratorT1ExactDecimalRefInst.next operands",
             "core.iter.sources.once.once edr", "core.iter.traits.iterator.Iterator.chain.default", loop)),
    (loop, (step,)),
    (step, ("core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next",
            "fixed_exact.normalized.ExactDecimalRef.is_zero",
            "fixed_exact.normalized.ExactDecimalRef.bit_len")),
    (accumulate, ()),
    (accumulate + "_loop", ()),
    (accumulate + "_loop.body", ()),
):
    code = statement(calls[name])
    if not code.startswith(f"def {name}\n"):
        raise ValueError(f"Extracted product declaration has no body: {name}")
    if any(code.count(dep) != 1 for dep in dependencies):
        raise ValueError(f"Unexpected extracted product traversal: {name}")
if re.search(r"(?m)^\s*(?:sorry|admit)\s*$", "\n".join(calls.values())):
    raise ValueError("Incomplete product translation")
for name, block in calls.items():
    linked_division = name in {"div_word.div_word", "div_word.div_word_in_place"} and name in division
    if opaque_product(block) and not linked_division:
        raise ValueError(f"Extracted product declaration has no body: {name}")
    if name in division:
        if block != division[name]:
            raise ValueError(f"Declaration differs from DivisionProbe: {name}")
    else:
        out.append(block + "\n\n")
out.append("end feelite_decnum\n")
Path("ProductCalleesLinked.lean").write_text("".join(out))
