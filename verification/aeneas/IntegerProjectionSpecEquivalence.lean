import IntegerProjectionFinalStatementTypes
import IntegerProjectionSpecIndependent

open Aeneas.Std (I64 Result)
open Feelite
open feelite_decnum.fixed_index (FixedI64 IntegerParity)

namespace Feelite.IntegerProjectionSpecEquivalence

private theorem coefficientValue_eq (x : IntegerProjectionSpec.FixedExactDecimal) :
    IntegerProjectionSpec.coefficientValue x.coefficient = IntegerProjectionSpecIndependent.coefficientValue x := by
  unfold IntegerProjectionSpec.coefficientValue IntegerProjectionSpecIndependent.coefficientValue
  induction x.coefficient.val with
  | nil => rfl
  | cons w ws ih => simp only [List.foldr_cons, IntegerProjectionSpecIndependent.limbsValue, ih]

private theorem ten_zpow (e : ℤ) :
    (10 : ℚ) ^ e = (10 : ℚ) ^ e.toNat / (10 : ℚ) ^ (-e).toNat := by
  cases e with
  | ofNat n => simp [zpow_natCast]
  | negSucc n =>
    have hn : (-Int.negSucc n).toNat = n + 1 := by omega
    rw [zpow_negSucc, hn]
    change ((10 : ℚ) ^ (n + 1))⁻¹ = (10 : ℚ) ^ (0 : ℕ) / (10 : ℚ) ^ (n + 1)
    simp

theorem exactValue_eq_value (x : IntegerProjectionSpec.FixedExactDecimal) :
    IntegerProjectionSpec.exactValue x = IntegerProjectionSpecIndependent.value x := by
  unfold IntegerProjectionSpec.exactValue IntegerProjectionSpecIndependent.value
  rw [coefficientValue_eq, ten_zpow]
  cases x.negative <;> simp [neg_div, mul_div_assoc]

private theorem i64_range_iff (q : ℚ) (hi : q.den = 1) :
    ((IntegerProjectionSpecIndependent.i64Min : ℚ) ≤ q ∧ q ≤ (IntegerProjectionSpecIndependent.i64Max : ℚ)) ↔
      (-(2 ^ 63 : ℤ) ≤ q.num ∧ q.num < (2 ^ 63 : ℤ)) := by
  have hq : q = (q.num : ℚ) := ((Rat.den_eq_one_iff q).1 hi).symm
  have lower : (IntegerProjectionSpecIndependent.i64Min : ℚ) ≤ q ↔
      IntegerProjectionSpecIndependent.i64Min ≤ q.num := by
    rw [hq]
    simp
  have upper : q ≤ (IntegerProjectionSpecIndependent.i64Max : ℚ) ↔
      q.num ≤ IntegerProjectionSpecIndependent.i64Max := by
    rw [hq]
    simp
  rw [lower, upper]
  unfold IntegerProjectionSpecIndependent.i64Min IntegerProjectionSpecIndependent.i64Max
  omega

private theorem requiredFixedI64_allowed (x : IntegerProjectionSpec.FixedExactDecimal) :
    IntegerProjectionSpecIndependent.FixedI64Allowed x (IntegerProjectionSpec.requiredFixedI64 x) := by
  let q := IntegerProjectionSpec.exactValue x
  unfold IntegerProjectionSpec.requiredFixedI64
  by_cases hi : q.den = 1
  · rw [ite_eq_right (not_not_intro hi)]
    by_cases hr : -(2 ^ 63 : ℤ) ≤ q.num ∧ q.num < (2 ^ 63 : ℤ)
    · rw [dite_eq_left hr]
      change IntegerProjectionSpecIndependent.value x = ((I64.ofIntCore q.num hr).val : ℚ)
      rw [← exactValue_eq_value, I64.ofInt_val_eq]
      exact ((Rat.den_eq_one_iff q).1 hi).symm
    · rw [dite_eq_right hr]
      simp only [IntegerProjectionSpecIndependent.FixedI64Allowed, ← exactValue_eq_value,
        IntegerProjectionSpecIndependent.isInteger_iff]
      exact ⟨hi, fun h => hr ((i64_range_iff q hi).mp h)⟩
  · rw [ite_eq_left hi]
    simpa only [IntegerProjectionSpecIndependent.FixedI64Allowed, ← exactValue_eq_value,
      IntegerProjectionSpecIndependent.isInteger_iff] using hi

theorem fixedI64_allowed_iff (x : IntegerProjectionSpec.FixedExactDecimal) (r : FixedI64) :
    r = IntegerProjectionSpec.requiredFixedI64 x ↔ IntegerProjectionSpecIndependent.FixedI64Allowed x r :=
  ⟨fun h => h.symm ▸ requiredFixedI64_allowed x,
    fun h => IntegerProjectionSpecIndependent.fixedI64_unique x _ _ h (requiredFixedI64_allowed x)⟩

private theorem requiredIntegerParity_allowed (x : IntegerProjectionSpec.FixedExactDecimal) :
    IntegerProjectionSpecIndependent.IntegerParityAllowed x (IntegerProjectionSpec.requiredIntegerParity x) := by
  let q := IntegerProjectionSpec.exactValue x
  unfold IntegerProjectionSpec.requiredIntegerParity
  by_cases hi : q.den = 1
  · rw [ite_eq_right (not_not_intro hi)]
    by_cases he : q.num % 2 = 0
    · rw [ite_eq_left he]
      simpa only [IntegerProjectionSpecIndependent.IntegerParityAllowed, IntegerProjectionSpecIndependent.IsEvenInteger,
        ← exactValue_eq_value, IntegerProjectionSpecIndependent.exists_int_eq_and_iff, Int.even_iff]
        using And.intro hi he
    · rw [ite_eq_right he]
      simpa only [IntegerProjectionSpecIndependent.IntegerParityAllowed, IntegerProjectionSpecIndependent.IsOddInteger,
        ← exactValue_eq_value, IntegerProjectionSpecIndependent.exists_int_eq_and_iff,
        ← Int.not_even_iff_odd, Int.even_iff] using And.intro hi he
  · rw [ite_eq_left hi]
    simpa only [IntegerProjectionSpecIndependent.IntegerParityAllowed, ← exactValue_eq_value,
      IntegerProjectionSpecIndependent.isInteger_iff] using hi

theorem integerParity_allowed_iff (x : IntegerProjectionSpec.FixedExactDecimal) (r : IntegerParity) :
    r = IntegerProjectionSpec.requiredIntegerParity x ↔ IntegerProjectionSpecIndependent.IntegerParityAllowed x r :=
  ⟨fun h => h.symm ▸ requiredIntegerParity_allowed x,
    fun h => IntegerProjectionSpecIndependent.integerParity_unique x _ _ h (requiredIntegerParity_allowed x)⟩

theorem iteration_allowed_iff (x : IntegerProjectionSpec.FixedExactDecimal)
    (r : IntegerProjectionFinalStatementTypes.IterationResult) :
    IntegerProjectionFinalStatementTypes.IterationAllowed x r ↔ IntegerProjectionSpecIndependent.IterationAllowed x r := by
  rcases r with n | e
  · simp only [IntegerProjectionFinalStatementTypes.IterationAllowed, IntegerProjectionSpecIndependent.IterationAllowed,
      ← exactValue_eq_value]
    constructor
    · rintro ⟨same, lo, hi⟩
      refine ⟨same.symm, ?_⟩
      rw [← same]
      exact abs_lt.mpr ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩
    · rintro ⟨same, within⟩
      rw [same] at within
      exact ⟨same.symm, by exact_mod_cast (abs_lt.mp within).1,
        by exact_mod_cast (abs_lt.mp within).2⟩
  · cases e with
    | Fractional =>
      simp only [IntegerProjectionFinalStatementTypes.IterationAllowed, IntegerProjectionSpecIndependent.IterationAllowed,
        ← exactValue_eq_value, IntegerProjectionSpecIndependent.isInteger_iff]
    | Magnitude =>
      simp only [IntegerProjectionFinalStatementTypes.IterationAllowed, IntegerProjectionSpecIndependent.IterationAllowed,
        ← exactValue_eq_value, IntegerProjectionSpecIndependent.isInteger_iff]
      constructor
      · rintro ⟨den, outside⟩
        refine ⟨den, le_of_not_gt ?_⟩
        intro within
        rw [← (Rat.den_eq_one_iff _).1 den] at within
        have lo : -(10 ^ 18 : Int) < (IntegerProjectionSpec.exactValue x).num := by
          exact_mod_cast (abs_lt.mp within).1
        have hi : (IntegerProjectionSpec.exactValue x).num < (10 ^ 18 : Int) := by
          exact_mod_cast (abs_lt.mp within).2
        omega
      · rintro ⟨den, outside⟩
        refine ⟨den, ?_⟩
        by_contra! within
        have h : |(IntegerProjectionSpec.exactValue x).num| < (10 : Int) ^ 18 := abs_lt.mpr within
        have hq : |((IntegerProjectionSpec.exactValue x).num : ℚ)| < (10 : ℚ) ^ 18 := by exact_mod_cast h
        rw [(Rat.den_eq_one_iff _).1 den] at hq
        exact (not_lt_of_ge outside) hq

end Feelite.IntegerProjectionSpecEquivalence

open Feelite.IntegerProjectionSpecEquivalence

theorem fixedI64_targets_equiv (f : IntegerProjectionSpec.FixedExactDecimal → Result FixedI64) :
    IntegerProjectionFinalStatementTypes.FixedI64Target f ↔ IntegerProjectionSpecIndependent.FixedI64Target f := by
  constructor
  · intro h x
    exact ⟨_, h x, (fixedI64_allowed_iff x _).mp rfl⟩
  · intro h x
    obtain ⟨r, hr, allowed⟩ := h x
    rw [hr, (fixedI64_allowed_iff x r).mpr allowed]

theorem integerParity_targets_equiv (f : IntegerProjectionSpec.FixedExactDecimal → Result IntegerParity) :
    IntegerProjectionFinalStatementTypes.IntegerParityTarget f ↔ IntegerProjectionSpecIndependent.IntegerParityTarget f := by
  constructor
  · intro h x
    exact ⟨_, h x, (integerParity_allowed_iff x _).mp rfl⟩
  · intro h x
    obtain ⟨r, hr, allowed⟩ := h x
    rw [hr, (integerParity_allowed_iff x r).mpr allowed]

theorem iterationEndpoint_targets_equiv
    (f : IntegerProjectionSpec.FixedExactDecimal → Result IntegerProjectionFinalStatementTypes.IterationResult) :
    IntegerProjectionFinalStatementTypes.IterationEndpointTarget f ↔
      IntegerProjectionSpecIndependent.IterationEndpointTarget f := by
  constructor
  · intro h x
    obtain ⟨r, returned, allowed⟩ := h x
    exact ⟨r, returned, (iteration_allowed_iff x r).mp allowed⟩
  · intro h x
    obtain ⟨r, returned, allowed⟩ := h x
    exact ⟨r, returned, (iteration_allowed_iff x r).mpr allowed⟩

set_option pp.fullNames true in
#check fixedI64_targets_equiv
set_option pp.fullNames true in
#check integerParity_targets_equiv
set_option pp.fullNames true in
#check iterationEndpoint_targets_equiv

#print axioms fixedI64_targets_equiv
#print axioms integerParity_targets_equiv
#print axioms iterationEndpoint_targets_equiv
#print axioms IntegerProjectionSpecIndependent.iteration_exists_unique
