import ExpLogAccuracySpec
import ExpLogRationalIrrationality

namespace Feelite.ExpLogExactness

open Aeneas Aeneas.Std
open DivisionSpec (FixedExactDecimal coefficientValue exactValue decimalValue)
open feelite_decnum

private theorem positive (x : FixedExactDecimal) (nonzero : coefficientValue x.coefficient ≠ 0)
    (sign : x.negative = false) : 0 < exactValue x := by
  have m : (0 : ℤ) < (coefficientValue x.coefficient : ℤ) := by
    exact_mod_cast Nat.pos_of_ne_zero nonzero
  simp only [exactValue, decimalValue, sign, Bool.false_eq_true, ite_false, eq_false m.ne']
  have : (0 : ℚ) < ((coefficientValue x.coefficient : ℤ) : ℚ) := by exact_mod_cast m
  positivity

theorem expContract (x : FixedExactDecimal) (s : DecimalScale)
    (sound : TranscendentalIntervalKernelFinal.Outcome x s) : ExpLogAccuracySpec.ExpContract x s := by
  obtain ⟨r, run, outcome⟩ := sound
  refine ⟨r, run, ?_⟩
  cases r with
  | Err error => exact outcome
  | Ok y =>
    obtain ⟨below, k, value, near, atZero⟩ := outcome
    refine ⟨below, k, value, ?_, near⟩
    intro w _ rational
    have zero : exactValue x = 0 := by
      by_contra nonzero
      exact ExpLogRationalIrrationality.exp_rat_ne_rat (exactValue x) nonzero w rational
    have one : w = 1 := by
      rw [zero] at rational
      have : ((1 : ℚ) : ℝ) = (w : ℝ) := by simpa using rational
      exact (Rat.cast_injective this).symm
    left
    rw [atZero zero, one]
    simp

theorem logContract (x : FixedExactDecimal) (s : DecimalScale)
    (nonzero : coefficientValue x.coefficient ≠ 0) (sign : x.negative = false)
    (sound : LogIntervalKernelFinal.Outcome x s) : ExpLogAccuracySpec.LogContract x s := by
  obtain ⟨y, run, k, value, near, above, under, atOne⟩ := sound
  refine ⟨y, run, k, value, ?_, near, above, under⟩
  intro w _ rational
  have one : exactValue x = 1 := by
    by_contra other
    exact ExpLogRationalIrrationality.log_rat_ne_rat (exactValue x) (positive x nonzero sign) other w rational
  have zero : w = 0 := by
    rw [one] at rational
    have : ((0 : ℚ) : ℝ) = (w : ℝ) := by simpa using rational
    exact (Rat.cast_injective this).symm
  left
  rw [atOne one, zero]
  simp

#print axioms expContract
#print axioms logContract

end Feelite.ExpLogExactness
