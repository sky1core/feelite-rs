import RoundedPowerQuantize

/-!
The decisions of `rounded_power::reciprocal_endpoint` over a mathematical endpoint, written by
hand for the limit `10^(38+s)`, and their agreement with the image of the reciprocal of the
endpoint value at the scale. No theorem relates `reciprocated` to the Rust function. The
quotient and remainder of `10^power` by the coefficient are taken directly: the digit loop of
the long division, `subtract_residue`, `residue_order`, the doubling of the remainder, the
remainder buffer and the accumulation into 256 bits are not modelled.
-/

namespace Feelite.RoundedPowerReciprocal

open Feelite.DivisionSpec (roundHalfEven)
open Feelite.DivisionProof (half_even_intCast)
open Feelite.RoundedPowerSpec Feelite.RoundedPowerArithmetic Feelite.RoundedPowerRounding
open Feelite.RoundedPowerBracket (width lt_width width_le)
open Feelite.RoundedPowerQuantize (image_of_units)

/-- The quotient of `n` by `c` with the half-even increment decided from twice the remainder
and the parity of the quotient. -/
def quotientUnits (c n : ℕ) : ℕ :=
  if c < 2 * (n % c) ∨ (2 * (n % c) = c ∧ n / c % 2 = 1) then n / c + 1 else n / c

/-- The units of `10^-s` that the reciprocal of the endpoint `c × 10^x` is rounded to, or
`none` for an overflow. -/
def reciprocated (s c : ℕ) (x : ℤ) : Option ℕ :=
  if (s : ℤ) - x + 1 < width c then some 0
  else if 38 + (s : ℤ) < (s : ℤ) - x + 1 - width c then none
  else if 10 ^ (38 + s) ≤ 10 ^ ((s : ℤ) - x).toNat / c then none
  else if 10 ^ (38 + s) ≤ quotientUnits c (10 ^ ((s : ℤ) - x).toNat) then none
  else some (quotientUnits c (10 ^ ((s : ℤ) - x).toNat))

theorem quotient_le_units (c n : ℕ) : n / c ≤ quotientUnits c n := by
  unfold quotientUnits
  split_ifs <;> omega

theorem quotient_units (c n : ℕ) (hc : 0 < c) :
    roundHalfEven ((n : ℚ) / (c : ℚ)) = (quotientUnits c n : ℤ) := by
  rw [half_even_quotient n c hc]
  unfold quotientUnits
  split_ifs <;> simp

theorem reciprocated_image (s c : ℕ) (x : ℤ) (hc : 0 < c) :
    (reciprocated s c x = none → image s (endpointValue c x)⁻¹ = none) ∧
      (∀ u, reciprocated s c x = some u → image s (endpointValue c x)⁻¹ = some (u : ℤ)) := by
  have ne : (10 : ℚ) ≠ 0 := by norm_num
  have ten : (1 : ℚ) ≤ 10 := by norm_num
  have cpos : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
  have wpos : 0 < width c := Nat.succ_pos _
  have lowq : (10 : ℚ) ^ (((width c - 1 : ℕ) : ℤ)) ≤ (c : ℚ) := by
    rw [zpow_natCast]
    exact_mod_cast width_le c hc.ne'
  have highq : (c : ℚ) ≤ (10 : ℚ) ^ ((width c : ℕ) : ℤ) := by
    rw [zpow_natCast]
    exact_mod_cast (lt_width c).le
  have scaled : (endpointValue c x)⁻¹ * (10 : ℚ) ^ s = (10 : ℚ) ^ ((s : ℤ) - x) / (c : ℚ) := by
    unfold endpointValue
    have hx : (10 : ℚ) ^ x ≠ 0 := zpow_ne_zero x ne
    rw [zpow_sub₀ ne, zpow_natCast]
    field_simp
  unfold reciprocated
  generalize (s : ℤ) - x = pw at scaled ⊢
  have units_eq : roundedUnits s (endpointValue c x)⁻¹ = roundHalfEven ((10 : ℚ) ^ pw / (c : ℚ)) := by
    unfold roundedUnits
    rw [scaled]
  split_ifs with h1 h2 h3 h4
  · have h10 : (10 : ℚ) ^ pw * 10 ≤ (c : ℚ) := by
      rw [← zpow_add_one₀ ne]
      exact le_trans (zpow_le_zpow_right₀ ten (by omega)) lowq
    have pwpos : (0 : ℚ) < (10 : ℚ) ^ pw := zpow_pos (by norm_num) pw
    have units : roundedUnits s (endpointValue c x)⁻¹ = ((0 : ℕ) : ℤ) := by
      rw [units_eq]
      simpa using half_even_small (y := (10 : ℚ) ^ pw / (c : ℚ)) (by positivity)
        (by rw [div_lt_iff₀ cpos]; linarith)
    have himg := image_of_units s _ _ units
    rw [ite_eq_right (by have : 0 < 10 ^ (38 + s) := by positivity
                         omega)] at himg
    refine ⟨?_, ?_⟩
    · intro h
      cases h
    intro u h
    cases h
    exact himg
  · have hm : (((10 : ℤ) ^ (38 + s) : ℤ) : ℚ) ≤ (10 : ℚ) ^ pw / (c : ℚ) := by
      push_cast
      rw [le_div_iff₀ cpos]
      calc (10 : ℚ) ^ (38 + s) * (c : ℚ) ≤ (10 : ℚ) ^ (38 + s) * (10 : ℚ) ^ ((width c : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_left highq (by positivity)
        _ = (10 : ℚ) ^ (((38 + s : ℕ) : ℤ) + ((width c : ℕ) : ℤ)) := by
            rw [zpow_add₀ ne, zpow_natCast, zpow_natCast]
        _ ≤ (10 : ℚ) ^ pw := zpow_le_zpow_right₀ ten (by push_cast; omega)
    have big : (10 : ℤ) ^ (38 + s) ≤ roundedUnits s (endpointValue c x)⁻¹ := by
      rw [units_eq]
      have := roundHalfEven_mono hm
      rwa [half_even_intCast] at this
    have himg : image s (endpointValue c x)⁻¹ = none := by
      unfold image
      rw [ite_eq_left big]
    refine ⟨fun _ => himg, ?_⟩
    intro u h
    cases h
  all_goals
    obtain ⟨P, hP⟩ : ∃ P : ℕ, pw = (P : ℤ) := ⟨pw.toNat, by omega⟩
    have hto : pw.toNat = P := by omega
    simp only [hto] at h3 ⊢
    try simp only [hto] at h4
    have units : roundedUnits s (endpointValue c x)⁻¹ = (quotientUnits c (10 ^ P) : ℤ) := by
      rw [units_eq, hP, zpow_natCast, ← quotient_units c (10 ^ P) hc]
      push_cast
      rfl
    have himg := image_of_units s _ _ units
  · rw [ite_eq_left (le_trans h3 (quotient_le_units c (10 ^ P)))] at himg
    refine ⟨fun _ => himg, ?_⟩
    intro u h
    cases h
  · rw [ite_eq_left h4] at himg
    refine ⟨fun _ => himg, ?_⟩
    intro u h
    cases h
  · rw [ite_eq_right h4] at himg
    refine ⟨?_, ?_⟩
    · intro h
      cases h
    intro u h
    cases h
    exact himg

end Feelite.RoundedPowerReciprocal
