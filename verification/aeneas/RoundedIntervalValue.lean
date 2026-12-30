import RoundedIntervalStore

namespace Feelite.RoundedIntervalValue

open Aeneas Aeneas.Std
open DivisionSpec (FixedExactDecimal coefficientValue exactValue decimalValue)
open DivisionProof (decimalValue_eq)
open feelite_decnum

theorem withoutPaddingValue (p : RoundedIntervalStore.Premises) (x : FixedExactDecimal)
    (low : -38 ≤ x.exponent.val) (high : x.exponent.val ≤ 0) :
    ∃ y, fixed_exact.normalized.FixedExactDecimal.without_padding x = .ok y ∧
      exactValue y = exactValue x := by
  obtain ⟨m, r, e, run, coefficient, _, exponent, _⟩ :=
    RoundedIntervalStore.padding_correct p x low high
  refine ⟨_, run, ?_⟩
  unfold exactValue
  change decimalValue (if x.negative then -(coefficientValue m : ℤ) else (coefficientValue m : ℤ))
      e.val = _
  rw [coefficient, exponent, decimalValue_eq, decimalValue_eq,
    zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0), zpow_natCast]
  cases x.negative <;> simp only [Bool.false_eq_true, ite_false, ite_true, Int.cast_neg] <;>
    push_cast <;> ring

#print axioms withoutPaddingValue

end Feelite.RoundedIntervalValue
