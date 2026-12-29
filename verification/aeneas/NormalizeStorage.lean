import NormalizeOuter
import DecimalNormalForm

namespace Feelite.DecimalNormalization
open Aeneas Aeneas.Std
open Feelite.DivisionSpec Feelite.DivisionProof

theorem normalized_below_min_refused {n : Nat} {e : Int} (sign : Bool)
    (below : e < -(2 ^ 63 : Int)) (reduced : n % 10 ≠ 0) :
    ¬ FitsStorage (decimalValue (signedCoefficient n sign) e) := by
  rintro ⟨c, f, _, range, value⟩
  have noFactor : ¬ (10 : Int) ∣ signedCoefficient n sign := by
    intro hd
    have nd : (10 : Nat) ∣ n := by
      cases sign with
      | false => exact_mod_cast (show (10 : Int) ∣ (n : Int) from hd)
      | true =>
        have hneg : (10 : Int) ∣ -(n : Int) := hd
        have hpos : (10 : Int) ∣ (n : Int) := by simpa using hneg
        exact_mod_cast hpos
    exact reduced (Nat.mod_eq_zero_of_dvd nd)
  have ordered : e ≤ f := by unfold FitsI64 at range; omega
  rw [decimalValue_eq, decimalValue_eq] at value
  have eq := (PublicClassificationSpecIndependent.normalForm_unique_le ordered noFactor value.symm).2
  unfold FitsI64 at range
  omega

theorem above_max_storage_lower_bound {n : Nat} {e : Int} (sign : Bool)
    (above : MaxExponent ≤ e)
    (fits : FitsStorage (decimalValue (signedCoefficient n sign) e)) :
    n * 10 ^ (e - MaxExponent).toNat < 2 ^ 256 := by
  obtain ⟨c, f, cap, range, value⟩ := fits
  have fm : f ≤ MaxExponent := by unfold FitsI64 at range; unfold MaxExponent; omega
  let k := (e - f).toNat
  have ek : e = f + (k : Int) := by
    dsimp [k]
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ e - f)]
    omega
  have kd : (e - MaxExponent).toNat ≤ k := by
    exact Int.toNat_le_toNat (by omega)
  rw [decimalValue_eq, decimalValue_eq] at value
  have hs : (10 : ℚ) ^ e = (10 : ℚ) ^ f * 10 ^ k := by
    conv_lhs => rw [ek]
    rw [zpow_add₀ (by decide : (10 : ℚ) ≠ 0), zpow_natCast]
  have rational : (c : ℚ) = (signedCoefficient n sign : ℚ) * 10 ^ k := by
    apply mul_right_cancel₀ (zpow_ne_zero f (by decide : (10 : ℚ) ≠ 0))
    rw [value, hs]
    ring
  have integer : c = signedCoefficient n sign * (10 : Int) ^ k := by exact_mod_cast rational
  have magnitude : c.natAbs = n * 10 ^ k := by
    rw [integer, Int.natAbs_mul, Int.natAbs_pow]
    cases sign <;> simp [signedCoefficient]
  rw [magnitude] at cap
  exact lt_of_le_of_lt (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide) kd)) cap

#print axioms normalized_below_min_refused
#print axioms above_max_storage_lower_bound
end Feelite.DecimalNormalization
