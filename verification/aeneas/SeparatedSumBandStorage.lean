import SeparatedSumBandSpec
import ExactDecimalArithmeticGap
import Batteries.Tactic.OpenPrivate

namespace Feelite.SeparatedSumBand

open ExactDecimalArithmeticSpec SeparatedSumBandSpec ExactDecimalArithmeticProof
open private largeGapNoStorage_of_le decimalValue_shift coefficient_eq_of_decimalValue_eq from ExactDecimalArithmeticGap

theorem pair_too_wide (low high e : Int) (gap : Nat)
    (bound : low.natAbs < 2 ^ 256) (ten : ¬ (10 : Int) ∣ low)
    (nonzero : high ≠ 0) (far : 78 ≤ gap) :
    ¬ FitsStorage (Total low high e gap) := by
  unfold Total
  rw [add_comm]
  apply largeGapNoStorage_of_le _ _ _ _ nonzero bound ten (by omega)
  simpa using far

private theorem width_after_shift {n gap size : Nat}
    (small : size < 2 ^ 256) (far : n + 78 ≤ gap) :
    2 * (size * 10 ^ n) < 10 ^ gap := by
  have ht : 2 * (2 ^ 256) < (10 : Nat) ^ 78 := by decide
  rw [← mul_assoc]
  have h := Nat.mul_lt_mul_of_pos_right (show 2 * size < 10 ^ 78 by omega)
    (show 0 < 10 ^ n by exact Nat.pow_pos (by decide))
  rw [← pow_add, Nat.add_comm 78 n] at h
  exact h.trans_le (Nat.pow_le_pow_right (by decide) far)

private theorem significant {low high : Int} {m gap : Nat}
    (bound : low.natAbs < 10 ^ m) (nonzero : high ≠ 0) (far : m + 77 ≤ gap) :
    10 ^ gap < 2 * (high * 10 ^ gap + low).natAbs := by
  have h : 10 ^ gap ≤ (high * 10 ^ gap).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
    exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr nonzero)
  have hlow := Nat.pow_le_pow_right (show 0 < 10 by decide)
    (show m + 1 ≤ gap by omega)
  rw [pow_succ] at hlow
  have triangle := Int.natAbs_sub_le (high * 10 ^ gap + low) low
  rw [add_sub_cancel_right] at triangle
  omega

private theorem limited_shift {low high d : Int} {m gap n : Nat}
    (live : low ≠ 0) (bound : low.natAbs < 10 ^ m) (far : m ≤ gap)
    (heq : d * 10 ^ n = high * 10 ^ gap + low) : n < m := by
  by_contra! h
  have hd : (10 : Int) ^ m ∣ d * 10 ^ n :=
    dvd_mul_of_dvd_right (pow_dvd_pow 10 h) d
  rw [heq] at hd
  have hh : (10 : Int) ^ m ∣ high * 10 ^ gap :=
    dvd_mul_of_dvd_right (pow_dvd_pow 10 far) high
  have hl := Int.natAbs_dvd_natAbs.mpr ((Int.dvd_add_right hh).mp hd)
  rw [Int.natAbs_pow] at hl
  exact (not_le_of_gt bound) (Nat.le_of_dvd (Int.natAbs_pos.mpr live) hl)

theorem bands_too_wide (low high e : Int) (w gap : Nat) (pos : 0 < w)
    (live : low ≠ 0) (bound : low.natAbs < 2 ^ (64 * w))
    (nonzero : high ≠ 0) (far : 20 * w + 77 ≤ gap) :
    ¬ FitsStorage (Total low high e gap) := by
  have digits : low.natAbs < 10 ^ (20 * w) := by
    apply bound.trans
    rw [pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  let c := high * 10 ^ gap + low
  have wide : 10 ^ gap < 2 * c.natAbs := significant digits nonzero far
  have total : Total low high e gap = decimalValue c e := by
    unfold Total
    rw [decimalValue_shift, add_comm]
    simp only [c, decimalValue, Int.cast_add, add_mul]
  rw [total]
  rintro ⟨d, f, hd, _, _, heq⟩
  by_cases h : f ≤ e
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h)
    rw [show e = f + (n : Int) by omega, decimalValue_shift] at heq
    rw [coefficient_eq_of_decimalValue_eq heq, Int.natAbs_mul, Int.natAbs_pow] at hd
    have hc := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) hd
    have hx := width_after_shift (n := 0) (gap := gap) hc (by omega)
    simp only [pow_zero, mul_one] at hx
    exact (not_lt_of_ge wide.le) hx
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ f - e by omega)
    rw [show f = e + (n : Int) by omega, decimalValue_shift] at heq
    have eq := coefficient_eq_of_decimalValue_eq heq
    have hn' := limited_shift live digits (show 20 * w ≤ gap by omega) eq
    rw [← eq, Int.natAbs_mul, Int.natAbs_pow] at wide
    exact (not_lt_of_ge wide.le) (width_after_shift hd (by omega))

end Feelite.SeparatedSumBand
