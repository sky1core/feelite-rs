from pathlib import Path
import sys

source, out = map(Path, sys.argv[1:])


def replace_once(text, before, after):
    if text.count(before) != 1:
        raise ValueError(f"Unexpected comparison proof declaration: {before!r}")
    return text.replace(before, after)


scale = (source / "IntegerProjectionScale.lean").read_text()
for before, after in (
    ("namespace Feelite.IntegerProjectionProofs", "namespace Feelite.DivisionComparisonScale"),
    ("end Feelite.IntegerProjectionProofs", "end Feelite.DivisionComparisonScale"),
    ("open feelite_decnum IntegerProjectionPremises ExactComparisonPremiseModels", "open feelite_decnum IntegerProjectionPremises ExactComparisonPremiseModels IntegerProjectionProofs"),
):
    scale = replace_once(scale, before, after)
(out / "DivisionComparisonScale.lean").write_text(scale)

cmp = (source / "NumberCmp.lean").read_text()
cmp = replace_once(cmp, "import NumberContractDefinitions\n", "import DivisionProbe\nimport NumberContractDefinitions\n")
cmp = cmp.replace("Feelite.NumberCmp", "Feelite.DivisionNumberCmp")
cmp = cmp.replace("feelite.feelite_decnum.", "feelite_decnum.")
cmp = cmp.replace("feelite.core.", "feelite_decnum.core.")
cmp = cmp.replace("feelite.Shared0A.", "feelite_decnum.Shared0A.")
cmp = cmp.replace("IteratorCmpBoundary.{0,0,0,0}",
                  "ExactComparisonPremiseModels.IteratorCmpPremise feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default")
cmp = cmp.replace("ReferenceOrdBoundary.{0}",
                  "ExactComparisonPremiseModels.ReferenceOrdPremise feelite_decnum.Shared0A.Insts.CoreCmpOrd.cmp")
(out / "DivisionNumberCmp.lean").write_text(cmp)

magnitude = (source / "NumberMagnitude.lean").read_text()
start = "private theorem ordering_sign_u128"
end = "private theorem narrowPair"
if magnitude.count(start) != 1 or magnitude.count(end) != 1:
    raise ValueError("Unexpected comparison kernel proof boundaries")
magnitude = magnitude[magnitude.index(start):magnitude.index(end)]
magnitude = magnitude.replace("feelite.feelite_decnum.", "feelite_decnum.")
magnitude = magnitude.replace("feelite.core.", "feelite_decnum.core.")
magnitude = magnitude.replace("NumberScale.small_power10_exact", "IntegerProjectionProofs.small_power10_correct")
magnitude = magnitude.replace("NumberScale.ok_of_spec", "IntegerProjectionProofs.ok_of_spec")
magnitude = magnitude.replace("NumberScale.scale_correct", "DivisionComparisonScale.scale_correct")
magnitude = magnitude.replace("cmp_mag_exact", "DivisionNumberCmp.cmp_mag_sign")
magnitude = replace_once(magnitude, "[scaledValue, valueX, valueY]",
                         "[DivisionNumberCmp.magnitude_eq_target, scaledValue, valueX, valueY]")
magnitude = replace_once(magnitude, "cmp_mag_sign h.iteratorCmp h.referenceOrd",
                         "cmp_mag_sign h.iteratorCmp (by intro _ _ _ _; rfl)")
(out / "DivisionNumberMagnitude.lean").write_text(
    "import NumberMagnitude\nimport DivisionComparisonScale\nimport DivisionNumberCmp\n"
    "import IntegerProjectionDiscard\nimport Batteries.Tactic.OpenPrivate\n\nnamespace Feelite.DivisionNumberMagnitude\n\n"
    "open Aeneas Aeneas.Std Result ExactComparisonPremiseModels NumberCompareTarget feelite_decnum\n"
    "open private coefficient_u128_correct power10_u128_correct read_uint256_correct from IntegerProjectionDiscard\n"
    "\nstructure Contracts : Prop where\n"
    "  intrinsic : IntrinsicPremise feelite_decnum.core.num.U64.carrying_mul_add\n"
    "  firstMut : FirstMutPremise feelite_decnum.core.slice.Slice.first_mut.{0}\n"
    "  iteratorCmp : IteratorCmpPremise feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default.{0,0,0,0}\n"
    "  absDiff : AbsDiffPremise feelite_decnum.core.num.I64.abs_diff\n\n"
    + magnitude + "\nend Feelite.DivisionNumberMagnitude\n"
)
