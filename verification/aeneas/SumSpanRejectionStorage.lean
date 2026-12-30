import SumSpanRejectionSpec
import DivisionNormalize
import SumDecimalAlignmentShift

namespace Feelite.SumSpanRejection

open SumSpanRejectionSpec
open DivisionSpec (decimalValue)
open DivisionProof (decimalValue_eq)

private theorem decimal_shift (c e : Int) (n : Nat) :
    decimalValue c (e + (n : Int)) = decimalValue (c * 10 ^ n) e :=
  (SumDecimalAlignment.exact_value c e _ n rfl).symm

private theorem coefficient_eq {c d e : Int}
    (equal : decimalValue c e = decimalValue d e) : c = d := by
  simp only [decimalValue_eq] at equal
  exact_mod_cast mul_right_cancel₀ (zpow_ne_zero e (by decide : (10 : ℚ) ≠ 0)) equal

private theorem sum_magnitude {c h : Int} {m k : Nat}
    (small : 2 * c.natAbs < 10 ^ m) (nonzero : h ≠ 0) (gap : m ≤ k) :
    10 ^ k < 2 * (c + h * 10 ^ k).natAbs := by
  have upper : 10 ^ k ≤ (h * 10 ^ k).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
    exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr nonzero)
  have lower := small.trans_le (Nat.pow_le_pow_right (by decide : 0 < 10) gap)
  have triangle := Int.natAbs_sub_le (c + h * 10 ^ k) c
  rw [add_sub_cancel_left] at triangle
  omega

private theorem shifted_storage_magnitude {size n k : Nat}
    (stored : size < 2 ^ 256) (gap : n + 78 ≤ k) :
    2 * (size * 10 ^ n) < 10 ^ k := by
  have capacity : 2 * (2 ^ 256) < (10 : Nat) ^ 78 := by decide
  have h := Nat.mul_lt_mul_of_pos_right (show 2 * size < 10 ^ 78 by omega)
    (Nat.pow_pos (by decide : 0 < 10) : 0 < 10 ^ n)
  rw [← pow_add, Nat.add_comm 78 n] at h
  rw [← mul_assoc]
  exact h.trans_le (Nat.pow_le_pow_right (by decide) gap)

private theorem shift_le_padding {c h d : Int} {p n k : Nat}
    (padding : ¬ (10 : Int) ^ (p + 1) ∣ c) (gap : p + 1 ≤ k)
    (equal : d * 10 ^ n = c + h * 10 ^ k) : n ≤ p := by
  by_contra! tooFar
  have storedDiv : (10 : Int) ^ (p + 1) ∣ d * 10 ^ n :=
    dvd_mul_of_dvd_right (pow_dvd_pow 10 (by omega)) d
  have highDiv : (10 : Int) ^ (p + 1) ∣ h * 10 ^ k :=
    dvd_mul_of_dvd_right (pow_dvd_pow 10 gap) h
  rw [equal, add_comm c (h * 10 ^ k)] at storedDiv
  exact padding ((Int.dvd_add_right highDiv).mp storedDiv)

theorem impossible : Impossible := by
  rintro c h e m p k ⟨small, padding⟩ nonzero magGap padGap
  have magnitude := sum_magnitude small nonzero magGap
  have sumEq : decimalValue c e + decimalValue h (e + (k : Int)) =
      decimalValue (c + h * 10 ^ k) e := by
    rw [decimal_shift]
    simp only [decimalValue_eq, Int.cast_add, add_mul]
  rw [sumEq]
  rintro ⟨d, f, stored, _, equal⟩
  by_cases below : f ≤ e
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr below)
    rw [show e = f + (n : Int) by omega, decimal_shift] at equal
    rw [coefficient_eq equal, Int.natAbs_mul, Int.natAbs_pow] at stored
    have smaller := lt_of_le_of_lt
      (Nat.le_mul_of_pos_right (c + h * 10 ^ k).natAbs (Nat.pow_pos (by decide : 0 < 10)))
      stored
    have bound := shifted_storage_magnitude (n := 0) smaller (show 0 + 78 ≤ k by omega)
    simp only [pow_zero, mul_one] at bound
    exact (not_lt_of_ge magnitude.le) bound
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ f - e by omega)
    rw [show f = e + (n : Int) by omega, decimal_shift] at equal
    have aligned := coefficient_eq equal
    have shiftBound := shift_le_padding padding (show p + 1 ≤ k by omega) aligned
    rw [← aligned, Int.natAbs_mul, Int.natAbs_pow] at magnitude
    exact (not_lt_of_ge magnitude.le)
      (shifted_storage_magnitude stored (show n + 78 ≤ k by omega))

end Feelite.SumSpanRejection
