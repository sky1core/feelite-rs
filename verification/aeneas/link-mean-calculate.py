# SPDX-License-Identifier: Apache-2.0
from proof_sources import source_path
from pathlib import Path

from aeneas_declarations import regenerated_models
from aeneas_declarations import declarations, opaque_product, statement

division = declarations(source_path(regenerated_models(__file__), "DivisionProbe.lean").read_text())
out = [
    "import DivisionProbe\n\nset_option linter.unusedVariables false\n\n"
    "open Aeneas Aeneas.Std Result ControlFlow Error\n\n"
    "noncomputable section\n\nnamespace feelite_decnum\n\n"
]
calls = declarations(Path("MeanCalculate.lean").read_text())
entry = "fixed_division.mean_quotient.calculate"
for name in (entry, entry + "_loop", entry + "_loop.body"):
    if statement(calls[name]).split()[0] != "def":
        raise ValueError(f"Extracted mean declaration has no body: {name}")
for name, block in calls.items():
    if name in division:
        assert block == division[name], name
    else:
        if opaque_product(block):
            raise ValueError(f"Extracted mean declaration has no body: {name}")
        out.append(block + "\n\n")
out.append("end feelite_decnum\n")
text = "".join(out)
# Aeneas names both parent clauses of `ZeroablePrimitive` `markerCopyInst`;
# Lean rejects a structure with two fields of one name.
for old, new in [
    ('(parentClauses := ["markerCopyInst", "markerCopyInst"])',
     '(parentClauses := ["markerCopyInst", "markerCopyInst1"])'),
    ("  markerCopyInst : core.marker.Copy Self_NonZeroInner\n",
     "  markerCopyInst1 : core.marker.Copy Self_NonZeroInner\n"),
    ("  markerCopyInst := core.num.niche_types.NonZeroU64Inner.Insts.CoreMarkerCopy\n",
     "  markerCopyInst1 := core.num.niche_types.NonZeroU64Inner.Insts.CoreMarkerCopy\n"),
]:
    assert text.count(old) == 1, old
    text = text.replace(old, new)
Path("MeanCalculateLinked.lean").write_text(text)
