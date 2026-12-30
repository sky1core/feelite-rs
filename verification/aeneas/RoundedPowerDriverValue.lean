import BoundarySpec
import RoundedPowerDriverSpec
import NumberStorageProof
import RoundedPowerStageHalfEven

namespace Feelite.RoundedPowerDriver

open Aeneas Aeneas.Std Result
open BoundarySpec
open BoundaryPowerSpec hiding Span Number Failure Outcome DivisionKind
open RestatementView (StoredValue stored ValidSlots StoreValue)
open feelite.number (WideSlots)

theorem rounded_unique {s : ℕ} {q a b : ℚ}
    (ha : Rounded s q a) (hb : Rounded s q b) : a = b :=
  ((RoundedPowerStageHalfEven.rounded_iff s q a).mp ha).trans
    ((RoundedPowerStageHalfEven.rounded_iff s q b).mp hb).symm

theorem rounded_existsUnique (s : ℕ) (q : ℚ) : ∃! r, Rounded s q r :=
  ⟨RoundedPowerSpec.rounded s q, (RoundedPowerStageHalfEven.rounded_iff _ _ _).mpr rfl,
    fun r h => (RoundedPowerStageHalfEven.rounded_iff s q r).mp h⟩

theorem operation_overflow_iff_of_rounded {s : ℕ} {q r : ℚ} (rounded : Rounded s q r) :
    Overflows s q ↔ (10 : ℚ) ^ 38 ≤ |q| ∨ (10 : ℚ) ^ 38 ≤ |r| := by
  constructor
  · rintro (big | ⟨r', hr', big⟩)
    · exact Or.inl big
    · rw [rounded_unique hr' rounded] at big
      exact Or.inr big
  · rintro (big | big)
    · exact Or.inl big
    · exact Or.inr ⟨r, rounded, big⟩

theorem ends_returned_number {stops span operands s q initial n left}
    {out : WideSlots}
    (ends : Ends stops span operands s q initial (.ok ((.value n, left), out))) :
  ∃ v, RestatementView.stored n = v ∧ Rounded s q (value v) ∧ ¬ Overflows s q := by
  rcases ends with ⟨result, slots, eq, observed⟩ | ⟨_, _, _, _, eq⟩
  · cases Result.ok_injective eq
    obtain ⟨_, r, fits, rounded, holds⟩ := observed
    refine ⟨stored n, rfl, ?_, fits⟩
    change Rounded s q (numberValue (stored n))
    rwa [holds.1]
  · change .ok _ = Std.bind (feelite.eval.numeric.range_overflow span (toStr "**")) _ at eq
    obtain ⟨diagnostic, _, ret⟩ := NumberStorageProof.bind_returned eq.symm
    cases Result.ok_injective ret

theorem ends_returned_failure {stops span operands s q initial f left}
    {out : WideSlots}
    (ends : Ends stops span operands s q initial (.ok ((.failure f, left), out))) :
  Overflows s q ∧ feelite.eval.numeric.range_overflow span (toStr "**") = .ok f := by
  rcases ends with ⟨result, slots, eq, observed⟩ | ⟨over, _, _, _, eq⟩
  · cases Result.ok_injective eq
    exact observed.2
  · change .ok _ = Std.bind (feelite.eval.numeric.range_overflow span (toStr "**")) _ at eq
    obtain ⟨diagnostic, run, ret⟩ := NumberStorageProof.bind_returned eq.symm
    cases Result.ok_injective ret
    exact ⟨over, run⟩

theorem ends_returned_number_agree
    {stops₁ stops₂ span₁ span₂ operands₁ operands₂ s q initial₁ initial₂ n₁ n₂ left₁ left₂}
    {out₁ out₂ : WideSlots}
    (run₁ : Ends stops₁ span₁ operands₁ s q initial₁ (.ok ((.value n₁, left₁), out₁)))
    (run₂ : Ends stops₂ span₂ operands₂ s q initial₂ (.ok ((.value n₂, left₂), out₂))) :
  ∃ v w, RestatementView.stored n₁ = v ∧ RestatementView.stored n₂ = w ∧ value v = value w ∧ ¬ Overflows s q := by
  obtain ⟨v, hv, rounded₁, fits⟩ := ends_returned_number run₁
  obtain ⟨w, hw, rounded₂, _⟩ := ends_returned_number run₂
  exact ⟨v, w, hv, hw, rounded_unique rounded₁ rounded₂, fits⟩

theorem ends_number_failure_disjoint
    {stops₁ stops₂ span₁ span₂ operands₁ operands₂ s q initial₁ initial₂ n f left₁ left₂}
    {out₁ out₂ : WideSlots}
    (num : Ends stops₁ span₁ operands₁ s q initial₁ (.ok ((.value n, left₁), out₁)))
    (failed : Ends stops₂ span₂ operands₂ s q initial₂ (.ok ((.failure f, left₂), out₂))) : False := by
  obtain ⟨_, _, _, fits⟩ := ends_returned_number num
  exact fits (ends_returned_failure failed).1

#print axioms rounded_unique
#print axioms rounded_existsUnique
#print axioms operation_overflow_iff_of_rounded
#print axioms ends_returned_number
#print axioms ends_returned_failure
#print axioms ends_returned_number_agree
#print axioms ends_number_failure_disjoint

end Feelite.RoundedPowerDriver
