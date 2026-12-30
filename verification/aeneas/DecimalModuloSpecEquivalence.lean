import DecimalModuloSpec
import DecimalModuloSpecIndependent

namespace Feelite.DecimalModuloEquivalence

open Feelite.DecimalModuloSpec (FixedExactDecimal ModuloResult Kernel)

private theorem foldr_eq_limbsValue (words : List Aeneas.Std.U64) :
    words.foldr (fun word higher => word.val + 2 ^ 64 * higher) 0 =
      DecimalModuloSpecIndependent.limbsValue words := by
  induction words with
  | nil => rfl
  | cons word words ih => simp only [List.foldr_cons, DecimalModuloSpecIndependent.limbsValue, ih]

theorem coefficientValue_eq (d : FixedExactDecimal) :
    DecimalModuloSpec.coefficientValue d.coefficient = DecimalModuloSpecIndependent.coefficientValue d :=
  foldr_eq_limbsValue d.coefficient.val

theorem exactValue_eq (d : FixedExactDecimal) :
    DecimalModuloSpec.exactValue d = DecimalModuloSpecIndependent.value d := by
  cases h : d.negative <;>
    simp [DecimalModuloSpec.exactValue, DecimalModuloSpec.decimalValue, DecimalModuloSpecIndependent.value, coefficientValue_eq, h]

theorem requiredRemainder_eq (a b : ℚ) :
    DecimalModuloSpec.requiredRemainder a b = DecimalModuloSpecIndependent.remainder a b := rfl

private theorem abs_decimalValue (c e : ℤ) :
    |DecimalModuloSpec.decimalValue c e| = (c.natAbs : ℚ) * 10 ^ e := by
  have powerNonnegative : 0 ≤ (10 : ℚ) ^ e := zpow_nonneg (by decide) _
  rw [DecimalModuloSpec.decimalValue, abs_mul, abs_of_nonneg powerNonnegative, Nat.cast_natAbs, Int.cast_abs]

private theorem exists_signedCoefficient {q : ℚ} {c : ℕ} {e : ℤ}
    (h : |q| = (c : ℚ) * 10 ^ e) :
    ∃ signed : ℤ, signed.natAbs = c ∧ DecimalModuloSpec.decimalValue signed e = q := by
  by_cases hq : 0 ≤ q
  · exact ⟨(c : ℤ), by simp, by simpa [DecimalModuloSpec.decimalValue, abs_of_nonneg hq] using h.symm⟩
  · refine ⟨-(c : ℤ), by simp, ?_⟩
    have eq := congrArg Neg.neg h.symm
    simpa [DecimalModuloSpec.decimalValue, abs_of_neg (lt_of_not_ge hq)] using eq

theorem fitsCoefficient_iff (q : ℚ) : DecimalModuloSpec.FitsCoefficient q ↔ DecimalModuloSpecIndependent.Fits256 q := by
  constructor
  · rintro ⟨c, e, bound, eq⟩
    exact ⟨c.natAbs, bound, e, eq ▸ abs_decimalValue c e⟩
  · rintro ⟨c, bound, e, eq⟩
    obtain ⟨signed, magnitude, value⟩ := exists_signedCoefficient eq
    exact ⟨signed, e, magnitude.symm ▸ bound, value⟩

theorem allowedResult_iff (dividend divisor : FixedExactDecimal) (result : ModuloResult) :
    DecimalModuloSpec.AllowedResult dividend divisor result ↔
      DecimalModuloSpecIndependent.Allowed dividend divisor result := by
  cases result with
  | Ok stored =>
    simp only [DecimalModuloSpec.AllowedResult, DecimalModuloSpecIndependent.Allowed,
      exactValue_eq, requiredRemainder_eq]
    constructor
    · rintro ⟨nonzero, correct⟩
      exact ⟨nonzero, correct ▸ DecimalModuloSpecIndependent.fits_value stored, correct⟩
    · rintro ⟨nonzero, _, correct⟩
      exact ⟨nonzero, correct⟩
  | Err error =>
    cases error <;>
      simp only [DecimalModuloSpec.AllowedResult, DecimalModuloSpecIndependent.Allowed,
        exactValue_eq, requiredRemainder_eq, fitsCoefficient_iff]

theorem target_iff (k : Kernel) : DecimalModuloSpec.Target k ↔ DecimalModuloSpecIndependent.TargetFor k := by
  simp only [DecimalModuloSpec.Target, DecimalModuloSpecIndependent.TargetFor, allowedResult_iff]

#check foldr_eq_limbsValue
#check coefficientValue_eq
#check exactValue_eq
#check requiredRemainder_eq
#check abs_decimalValue
#check exists_signedCoefficient
#check fitsCoefficient_iff
#check allowedResult_iff
#check target_iff

#print axioms foldr_eq_limbsValue
#print axioms coefficientValue_eq
#print axioms exactValue_eq
#print axioms requiredRemainder_eq
#print axioms abs_decimalValue
#print axioms exists_signedCoefficient
#print axioms fitsCoefficient_iff
#print axioms allowedResult_iff
#print axioms target_iff

end Feelite.DecimalModuloEquivalence
