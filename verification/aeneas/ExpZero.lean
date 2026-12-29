import TranscendentalIntervalKernelFinal
import ExpLogKernelInputs

namespace Feelite.ExpZero

open Aeneas Aeneas.Std
open DivisionSpec (FixedExactDecimal coefficientValue exactValue decimalValue)
open DivisionProof (is_zero_correct exactValue_zero_iff decimalValue_eq)
open TranscendentalIntervalKernelFinal (Outcome ticks limit)
open ExpLogKernelInputs (from_u64_value)
open feelite_decnum feelite_decnum.fixed_exp_log

theorem unit_below_limit (s : ℕ) : (10 : ℝ) ^ s < limit s := by
  have hpow : (1 : ℝ) ≤ 10 ^ s := one_le_pow₀ (by norm_num)
  unfold limit
  rw [pow_add]
  norm_num
  linarith

private theorem unit_decimalValue (s : ℕ) : decimalValue ((10 ^ s : ℕ) : ℤ) (-(s : ℤ)) = 1 := by
  rw [decimalValue_eq]
  push_cast
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0)]
  simp

theorem outcome (x : FixedExactDecimal) (s : DecimalScale)
    (zero : coefficientValue x.coefficient = 0) : Outcome x s := by
  unfold Outcome decimal_exp
  rw [is_zero_correct, Std.bind_ok]
  have hx := (exactValue_zero_iff x).mpr zero
  have ht : ticks x s.val = (10 : ℝ) ^ s.val := by simp [ticks, hx]
  obtain ⟨y, hy, hv⟩ := from_u64_value 1#u64
  have hyv : exactValue y = 1 := hv
  simp only [zero, decide_true, ite_true, hy, Std.bind_ok]
  refine ⟨.Ok y, rfl, ht ▸ unit_below_limit s.val, 10 ^ s.val, ?_, ?_, fun _ => rfl⟩
  · rw [hyv, unit_decimalValue]
  · rw [ht]
    push_cast
    simp

#print axioms outcome

end Feelite.ExpZero
