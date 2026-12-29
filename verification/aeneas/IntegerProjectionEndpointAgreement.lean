import IntegerProjectionStandardDischarged
import IntegerProjectionSpecEquivalence

namespace Feelite.IntegerProjectionEndpointAgreement
open Aeneas.Std
open Feelite.IntegerProjectionSpecIndependent (Decimal value IsInteger)
open Feelite.IntegerProjectionSpec (operand)
open feelite_decnum.fixed_index (bounded_integer_endpoint)

theorem result (h : IntegerProjectionStandardDischarged.RemainingPremises) (x : Decimal) :
    let run := do
      let r ← operand x
      bounded_integer_endpoint r
    (∀ n : I64, run = .ok (.Ok n) ↔
      value x = (n.val : ℚ) ∧ |value x| < 10 ^ 18) ∧
    (run = .ok (.Err .Fractional) ↔ ¬ IsInteger (value x)) ∧
    (run = .ok (.Err .Magnitude) ↔
      IsInteger (value x) ∧ 10 ^ 18 ≤ |value x|) := by
  intro run
  obtain ⟨r, returned, accepted⟩ := IntegerProjectionStandardDischarged.iterationEndpoint h x
  have runEq : run = .ok r := returned
  rw [runEq, ← IntegerProjectionSpecEquivalence.exactValue_eq_value]
  cases r with
  | Ok k =>
    obtain ⟨same, lo, hi⟩ := accepted
    rw [← same]
    have within : |(k.val : ℚ)| < (10 : ℚ) ^ 18 :=
      abs_lt.mpr ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩
    have whole : IsInteger (k.val : ℚ) := ⟨_, rfl⟩
    refine ⟨fun n => ⟨?_, ?_⟩, by simp [whole], by simp [not_le.mpr within]⟩
    · intro eq
      cases Result.ok_injective eq
      exact ⟨rfl, within⟩
    · rintro ⟨eq, _⟩
      rw [IScalar.val_eq_imp k n (Int.cast_injective (α := ℚ) eq)]
  | Err err =>
    cases err with
    | Fractional =>
      have fraction : ¬ IsInteger (IntegerProjectionSpec.exactValue x) := by
        rw [IntegerProjectionSpecIndependent.isInteger_iff]
        exact accepted
      refine ⟨fun n => iff_of_false (by simp) (fun a => fraction ⟨_, a.1⟩), ?_, ?_⟩ <;>
        simp [fraction]
    | Magnitude =>
      obtain ⟨den, outside⟩ := accepted
      have whole := (IntegerProjectionSpecIndependent.isInteger_iff _).2 den
      have large : (10 : ℚ) ^ 18 ≤ |IntegerProjectionSpec.exactValue x| := by
        apply le_of_not_gt
        intro within
        rw [← (Rat.den_eq_one_iff _).1 den] at within
        have lo : -(10 ^ 18 : Int) < (IntegerProjectionSpec.exactValue x).num := by
          exact_mod_cast (abs_lt.mp within).1
        have hi : (IntegerProjectionSpec.exactValue x).num < (10 ^ 18 : Int) := by
          exact_mod_cast (abs_lt.mp within).2
        omega
      simp [whole, large, not_lt.mpr large]

theorem independent (h : IntegerProjectionStandardDischarged.RemainingPremises) :
    IntegerProjectionSpecIndependent.IterationEndpointStatement :=
  (iterationEndpoint_targets_equiv _).mp (IntegerProjectionStandardDischarged.iterationEndpoint h)

#print axioms result
#print axioms independent
end Feelite.IntegerProjectionEndpointAgreement
