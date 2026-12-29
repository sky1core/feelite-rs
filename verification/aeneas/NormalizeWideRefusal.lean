import NormalizeStorage
import TrailingZeroWords

namespace Feelite.WideDecimalNormalization

open Aeneas Aeneas.Std
open Feelite.DivisionSpec Feelite.DivisionProof Feelite.DivisionCorePremises
open Feelite.DecimalNormalization

theorem overCapacity (w : Slice U64) (wide : 4 < w.val.length)
    (trimmed : NonzeroEnd w.val) : 2 ^ 256 ≤ wordsValue w.val := by
  have ne : w.val ≠ [] := by intro h; simp [h] at wide
  let last := w.val.getLast ne
  have nz := trimmed last (List.getLast?_eq_some_getLast ne)
  have hsplit : w.val.dropLast ++ [last] = w.val := List.dropLast_concat_getLast ne
  have hw : 4 ≤ w.val.dropLast.length := by
    have h := congrArg List.length hsplit
    simp only [List.length_append, List.length_singleton] at h
    omega
  have hradix : 2 ^ 256 ≤ radix ^ w.val.dropLast.length := by
    have h := Nat.pow_le_pow_right (by decide : 0 < radix) hw
    exact h
  have hlast : 1 ≤ wordsValue [last] := by
    simp only [words_cons, words_nil, Nat.mul_zero, Nat.add_zero]
    omega
  rw [← hsplit, words_append]
  calc
    2 ^ 256 ≤ radix ^ w.val.dropLast.length := hradix
    _ = radix ^ w.val.dropLast.length * 1 := (Nat.mul_one _).symm
    _ ≤ radix ^ w.val.dropLast.length * wordsValue [last] := Nat.mul_le_mul_left _ hlast
    _ ≤ _ := Nat.le_add_left _ _

theorem wide_refused {n : Nat} {e : Int} (sign : Bool) (wide : 2 ^ 256 ≤ n)
    (terminal : DecimalNormalization.MaxExponent ≤ e ∨ n % 10 ≠ 0) :
    ¬ FitsStorage (decimalValue (signedCoefficient n sign) e) := by
  intro fit
  by_cases high : DecimalNormalization.MaxExponent ≤ e
  · have cap := above_max_storage_lower_bound sign high fit
    have positive : 0 < (10 : Nat) ^ (e - DecimalNormalization.MaxExponent).toNat := by positivity
    have power : 1 ≤ 10 ^ (e - DecimalNormalization.MaxExponent).toNat := by omega
    have bound := Nat.mul_le_mul_left n power
    rw [Nat.mul_one] at bound
    omega
  have reduced : n % 10 ≠ 0 := terminal.resolve_left high
  obtain ⟨c, f, cap, _, value⟩ := fit
  by_cases le : e ≤ f
  · have noFactor : ¬ (10 : Int) ∣ signedCoefficient n sign := by
      intro hd
      have nd : (10 : Nat) ∣ n := by
        cases sign with
        | false => exact_mod_cast (show (10 : Int) ∣ (n : Int) from hd)
        | true =>
          have hneg : (10 : Int) ∣ -(n : Int) := hd
          have hpos : (10 : Int) ∣ (n : Int) := by simpa using hneg
          exact_mod_cast hpos
      exact reduced (Nat.mod_eq_zero_of_dvd nd)
    rw [decimalValue_eq, decimalValue_eq] at value
    rw [← (Feelite.PublicClassificationSpecIndependent.normalForm_unique_le le noFactor value.symm).1] at cap
    have abs : (signedCoefficient n sign).natAbs = n := by cases sign <;> simp [signedCoefficient]
    omega
  · let k := (e - f).toNat
    have ek : e = f + (k : Int) := by
      dsimp [k]
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ e - f)]
      omega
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
    have positive : 0 < (10 : Nat) ^ k := by positivity
    have power : 1 ≤ 10 ^ k := by omega
    have bound := Nat.mul_le_mul_left n power
    rw [Nat.mul_one] at bound
    omega

#print axioms overCapacity
#print axioms wide_refused
end Feelite.WideDecimalNormalization
