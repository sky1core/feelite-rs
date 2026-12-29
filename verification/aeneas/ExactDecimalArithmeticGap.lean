import ExactDecimalArithmeticSpec
import Mathlib.Algebra.Divisibility.Basic

namespace Feelite.ExactDecimalArithmeticProof

open Feelite.ExactDecimalArithmeticSpec

private theorem decimalValue_shift (c e : Int) (n : Nat) :
    decimalValue c (e + (n : Int)) = decimalValue (c * 10 ^ n) e := by
  simp only [decimalValue, zpow_add₀ (by decide : (10 : ℚ) ≠ 0), zpow_natCast,
    Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [mul_comm ((10 : ℚ) ^ e), mul_assoc]

private theorem coefficient_eq_of_decimalValue_eq {c d e : Int}
    (h : decimalValue c e = decimalValue d e) : c = d := by
  unfold decimalValue at h
  exact_mod_cast mul_right_cancel₀ (zpow_ne_zero e (by decide : (10 : ℚ) ≠ 0)) h

private theorem noStorage_of_large_coefficient {c e : Int}
    (hc : 2 ^ 256 ≤ c.natAbs) (ht : ¬ (10 : Int) ∣ c) :
    ¬ FitsStorage (decimalValue c e) := by
  rintro ⟨d, f, hd, _, _, heq⟩
  by_cases hef : e < f
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ f - e - 1 by omega)
    have hf : f = e + ((n + 1 : Nat) : Int) := by omega
    rw [hf, decimalValue_shift] at heq
    rw [← coefficient_eq_of_decimalValue_eq heq] at ht
    exact ht (dvd_mul_of_dvd_right (dvd_pow_self 10 (Nat.succ_ne_zero n)) d)
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ e - f by omega)
    have he : e = f + (n : Int) := by omega
    rw [he, decimalValue_shift] at heq
    rw [coefficient_eq_of_decimalValue_eq heq, Int.natAbs_mul, Int.natAbs_pow] at hd
    exact (not_lt_of_ge (hc.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))) hd

private theorem largeGapNoStorage_of_le (a b e f : Int)
    (ha : a ≠ 0) (bb : b.natAbs < 2 ^ 256) (tb : ¬ (10 : Int) ∣ b)
    (hle : f ≤ e) (gap : 78 ≤ (e - f).natAbs) :
    ¬ FitsStorage (decimalValue a e + decimalValue b f) := by
  let n := (e - f).natAbs
  have he : e = f + (n : Int) := by
    dsimp only [n]
    rw [Int.ofNat_natAbs_of_nonneg (sub_nonneg.mpr hle)]
    omega
  have hsum : decimalValue a e + decimalValue b f = decimalValue (a * 10 ^ n + b) f := by
    rw [he, decimalValue_shift]
    simp only [decimalValue, Int.cast_add, add_mul]
  rw [hsum]
  apply noStorage_of_large_coefficient
  · have hwide : 10 ^ 78 ≤ (a * 10 ^ n).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_pow]
      change 10 ^ 78 ≤ a.natAbs * 10 ^ n
      exact (Nat.pow_le_pow_right (by decide) gap).trans
        (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr ha))
    have htriangle := Int.natAbs_sub_le (a * 10 ^ n + b) b
    rw [add_sub_cancel_right] at htriangle
    have hbound : 2 ^ 256 + 2 ^ 256 ≤ (10 : Nat) ^ 78 := by decide
    omega
  · have hn : n ≠ 0 := by change 78 ≤ n at gap; omega
    have hdiv : (10 : Int) ∣ a * 10 ^ n :=
      dvd_mul_of_dvd_right (dvd_pow_self 10 hn) a
    exact fun h => tb ((Int.dvd_add_right hdiv).mp h)

theorem largeGapNoStorage (a b e f : Int)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (ba : a.natAbs < 2 ^ 256) (bb : b.natAbs < 2 ^ 256)
    (ta : ¬ (10 : Int) ∣ a) (tb : ¬ (10 : Int) ∣ b)
    (gap : 78 ≤ (e - f).natAbs) :
    ¬ FitsStorage (decimalValue a e + decimalValue b f) := by
  rcases le_total f e with hle | hle
  · exact largeGapNoStorage_of_le a b e f ha bb tb hle gap
  · rw [add_comm]
    apply largeGapNoStorage_of_le b a f e hb ba ta hle
    rwa [← neg_sub e f, Int.natAbs_neg]

end Feelite.ExactDecimalArithmeticProof
