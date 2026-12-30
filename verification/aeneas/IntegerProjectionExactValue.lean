import IntegerProjectionWords
import Mathlib.Data.Rat.Lemmas

namespace Feelite.IntegerProjectionProofs

open Aeneas Aeneas.Std IntegerProjectionSpec

def signedMagnitude (neg : Bool) (n : Nat) : Int := if neg then -(n : Int) else n

theorem exact_zero (x : FixedExactDecimal) (h : coefficientValue x.coefficient = 0) :
    exactValue x = 0 := by
  simp [exactValue, h]

theorem exact_nonnegative_exponent (x : FixedExactDecimal) (he : 0 ≤ x.exponent.val) :
    exactValue x = (signedMagnitude x.negative
      (coefficientValue x.coefficient * 10 ^ x.exponent.val.toNat) : ℚ) := by
  have hn : (-x.exponent.val).toNat = 0 := Int.toNat_of_nonpos (by omega)
  cases hb : x.negative <;>
    simp [exactValue, signedMagnitude, hn, hb, Nat.cast_mul, Nat.cast_pow]

theorem exact_negative_exponent (x : FixedExactDecimal) (he : x.exponent.val < 0) :
    exactValue x = (signedMagnitude x.negative (coefficientValue x.coefficient) : ℚ) /
      (10 : ℚ) ^ x.exponent.val.natAbs := by
  have hn : x.exponent.val.toNat = 0 := Int.toNat_of_nonpos he.le
  have ha : (-x.exponent.val).toNat = x.exponent.val.natAbs := by omega
  simp [exactValue, signedMagnitude, hn, ha]

theorem den_negative_exponent (x : FixedExactDecimal) (he : x.exponent.val < 0) :
    (exactValue x).den = 1 ↔ coefficientValue x.coefficient % 10 ^ x.exponent.val.natAbs = 0 := by
  rw [exact_negative_exponent x he]
  let n := coefficientValue x.coefficient
  let d : Nat := 10 ^ x.exponent.val.natAbs
  have hd : d ≠ 0 := (Nat.pow_pos (by decide)).ne'
  have hdcast : (d : ℚ) = (10 : ℚ) ^ x.exponent.val.natAbs := by simp [d]
  rw [← hdcast, ← Int.cast_natCast]
  rw [Rat.den_div_intCast_eq_one_iff _ _ (Int.ofNat_ne_zero.mpr hd), ← Nat.dvd_iff_mod_eq_zero]
  change ((d : Int) ∣ signedMagnitude x.negative n) ↔ d ∣ n
  cases x.negative <;> simp only [signedMagnitude, Bool.false_eq_true, ite_false, ite_true,
    Int.dvd_neg, Int.ofNat_dvd]

theorem exact_divisible (x : FixedExactDecimal) (he : x.exponent.val < 0)
    (h : coefficientValue x.coefficient % 10 ^ x.exponent.val.natAbs = 0) :
    exactValue x = (signedMagnitude x.negative
      (coefficientValue x.coefficient / 10 ^ x.exponent.val.natAbs) : ℚ) := by
  rw [exact_negative_exponent x he]
  let n := coefficientValue x.coefficient
  let d : Nat := 10 ^ x.exponent.val.natAbs
  have hdcast : (d : ℚ) = (10 : ℚ) ^ x.exponent.val.natAbs := by simp [d]
  have hdiv : ((n / d : Nat) : ℚ) = (n : ℚ) / (d : ℚ) :=
    Rat.natCast_div _ _ (Nat.dvd_iff_mod_eq_zero.mpr h)
  rw [← hdcast]
  change (signedMagnitude x.negative n : ℚ) / (d : ℚ) =
    (signedMagnitude x.negative (n / d) : ℚ)
  cases x.negative <;> simp only [signedMagnitude, Bool.false_eq_true, ite_false, ite_true,
    Int.cast_neg, Int.cast_natCast, neg_div, hdiv]

end Feelite.IntegerProjectionProofs
