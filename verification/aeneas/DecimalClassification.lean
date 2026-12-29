import DecimalStorage
import PublicClassificationSpecEquivalence

namespace Feelite.DecimalClassification

open Aeneas Aeneas.Std Result
open DecimalStorage
open PublicClassificationSpecIndependent (valueOf publishable_iff publicDigits valueOf_normalForm)

private theorem magnitude {c : ℕ} {e : ℤ}
    (h : PublicClassificationSpecIndependent.Publishable (valueOf c e)) : Fits 38 (valueOf c e) := by
  rcases (publishable_iff c e).mp h with rfl | ⟨mag, sig, _, places⟩
  · simpa [valueOf] using zero 38
  by_cases hc : c = 0
  · subst c
    simpa [valueOf] using zero 38
  have normal := valueOf_normalForm c e hc
  rw [normal.2]
  apply (normalized normal.1 38).mpr
  unfold publicDigits at sig places
  refine ⟨by simpa using lt_of_not_ge sig, by omega, ?_⟩
  rw [← normal.2]
  exact_mod_cast mag.2

private theorem publishable {c : ℕ} {e : ℤ} (fits : Fits 38 (valueOf c e)) :
    PublicClassificationSpecIndependent.Publishable (valueOf c e) := by
  rw [publishable_iff]
  by_cases hc : c = 0
  · exact Or.inl hc
  have normal := valueOf_normalForm c e hc
  have q := fits
  rw [normal.2] at q
  obtain ⟨sig, places, _⟩ := (normalized normal.1 38).mp q
  have upper : |valueOf c e| < (10 : ℚ) ^ (38 : ℤ) := by
    exact_mod_cast magnitude_lt fits
  refine Or.inr ⟨⟨?_, upper⟩, not_le.mpr (by simpa [publicDigits] using sig),
    upper.not_ge, by unfold publicDigits; omega⟩
  obtain ⟨m, s, _, hs, eq⟩ := fits
  have nz : m ≠ 0 := by
    rintro rfl
    apply hc
    exact (PublicClassificationSpecIndependent.valueOf_eq_zero c e).mp (by simpa using eq)
  have one : (1 : ℚ) ≤ |(m : ℚ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |m| from Int.add_one_le_iff.mpr (abs_pos.mpr nz))
  rw [eq, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℚ) < 10) _)]
  exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 10)
    (show (-38 : ℤ) ≤ -(s : ℤ) by omega)).trans
    (le_mul_of_one_le_left (zpow_nonneg (by norm_num : (0 : ℚ) ≤ 10) _) one)

theorem public_iff (c : feelite.feelite_decnum.Uint256) (e : I64) (negative : Bool) :
    PublicClassificationSpec.publishable (PublicClassificationSpec.decimalDigits (PublicClassificationSpec.coefficientValue c) e.val) ↔
      Fits 38 (((if negative then -(PublicClassificationSpec.coefficientValue c : ℤ)
        else PublicClassificationSpec.coefficientValue c : ℤ) : ℚ) * (10 : ℚ) ^ e.val) := by
  constructor
  · intro h
    have allowed := (allowedResult_iff_exactValue c e (.Ok ())).mp h
    have fits := magnitude (c := PublicClassificationSpecIndependent.coefficientValue c)
      (e := e.val) allowed
    rw [PublicClassificationSpecIndependent.coefficientValue_eq]
    cases negative
    · simpa [valueOf] using fits
    · simpa [valueOf] using neg fits
  · intro fits
    apply (allowedResult_iff_exactValue c e (.Ok ())).mpr
    apply publishable
    rw [PublicClassificationSpecIndependent.coefficientValue_eq] at fits
    cases negative
    · simpa [valueOf] using fits
    · simpa [valueOf] using neg fits

theorem classification (c : feelite.feelite_decnum.Uint256) (e : I64) (negative : Bool)
    (r : PublicClassificationSpec.Classification)
    (h : PublicClassificationSpec.allowedResult (PublicClassificationSpec.coefficientValue c) e.val r) :
    r = .Ok () ↔ Fits 38 (((if negative then -(PublicClassificationSpec.coefficientValue c : ℤ)
      else PublicClassificationSpec.coefficientValue c : ℤ) : ℚ) * (10 : ℚ) ^ e.val) := by
  rw [← public_iff]
  cases r with
  | Ok u =>
    cases u
    exact ⟨fun _ => h, fun _ => rfl⟩
  | Err err =>
    constructor
    · intro impossible
      cases impossible
    intro valid
    cases err with
    | Overflow => exact False.elim (h valid)
    | FractionalPrecision => exact False.elim (valid.2.1 h)
    | Precision => exact False.elim (valid.2.2 h)

end Feelite.DecimalClassification
