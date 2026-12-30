import NumberMagnitude
import ScalePremises

namespace Feelite.NumberMagnitude
open Aeneas.Std ExactComparisonPremiseModels

private def absDiffModel : AbsDiffFn := fun a b =>
  .ok (U64.ofNatCore (a.val - b.val).natAbs (by
    have ha := a.hBounds
    have hb := b.hBounds
    change -9223372036854775808 ≤ a.val ∧ a.val < 9223372036854775808 at ha
    change -9223372036854775808 ≤ b.val ∧ b.val < 9223372036854775808 at hb
    change (a.val - b.val).natAbs < 18446744073709551616
    omega))

theorem number_premises_jointly_satisfiable :
    ∃ (fi : IntrinsicFn) (ff : FirstMutFn.{0})
      (fc : IteratorCmpFn) (fo : ReferenceOrdFn) (fa : AbsDiffFn) (fr : RPositionFn),
      ContractsFor fi ff fc fo fa fr := by
  obtain ⟨fi, ff, hi, hf⟩ := NumberScale.scale_premises_jointly_satisfiable
  obtain ⟨fc, fo, hc, ho⟩ := compare_pair_satisfiable
  exact ⟨fi, ff, fc, fo, absDiffModel, rPositionModel,
    ⟨hi, hf, hc, ho, fun _ _ => ⟨_, rfl, U64.ofNatCore_val_eq _⟩,
      fun _ _ _ _ rest run => ⟨rest, run⟩⟩⟩

#print axioms number_iterator_cmp_defeq
#print axioms number_reference_ord_defeq
#print axioms number_premises_jointly_satisfiable

end Feelite.NumberMagnitude
