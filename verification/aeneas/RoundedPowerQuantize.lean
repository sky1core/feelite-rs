import RoundedPowerRounding
import RoundedPowerBracket

/-!
The decisions of `rounded_power::Bound::quantize` over a mathematical endpoint, written by
hand for the quantum `10^-s` and the limit `10^(38+s)`, and their agreement with the image of
the endpoint value at the scale. No theorem relates `quantized` to the Rust function, and the
digit accumulation into 256 bits is not modelled.
-/

namespace Feelite.RoundedPowerQuantize

open Feelite.DivisionSpec (roundHalfEven)
open Feelite.DivisionProof (half_even_intCast)
open Feelite.RoundedPowerSpec Feelite.RoundedPowerArithmetic Feelite.RoundedPowerRounding
open Feelite.RoundedPowerBracket (width lt_width width_le)

/-- The kept coefficient after `k` discarded digits, with the half-even increment decided from
the leading discarded digit, a nonzero lower digit, and the parity of the kept coefficient. -/
def bumped (c k : ℕ) : ℕ :=
  if (5 < c / 10 ^ (k - 1) % 10 ∨
        (c / 10 ^ (k - 1) % 10 = 5 ∧ ¬ c / 10 ^ k % 2 = 1 ∧ c % 10 ^ (k - 1) ≠ 0)) ∨
      (c / 10 ^ (k - 1) % 10 = 5 ∧ c / 10 ^ k % 2 = 1)
  then c / 10 ^ k + 1 else c / 10 ^ k

/-- A coefficient and exponent with the value that the endpoint `c × 10^x` is rounded to at
scale `s`, or `none` for an overflow. An endpoint that is already a multiple of `10^-s` keeps
its own coefficient and exponent. -/
def quantized (s c : ℕ) (x : ℤ) : Option (ℕ × ℤ) :=
  if 38 < x + width c then none
  else if -(s : ℤ) ≤ x then some (c, x)
  else if width c < (-(s : ℤ) - x).toNat then some (0, -(s : ℤ))
  else if 10 ^ (38 + s) ≤ bumped c (-(s : ℤ) - x).toNat then none
  else some (bumped c (-(s : ℤ) - x).toNat, -(s : ℤ))

theorem bumped_units (c k : ℕ) (hk : 0 < k) :
    roundHalfEven ((c : ℚ) / ((10 ^ k : ℕ) : ℚ)) = (bumped c k : ℤ) := by
  rw [half_even_discard c k hk]
  unfold bumped
  have e : ((5 < c / 10 ^ (k - 1) % 10 ∨
        (c / 10 ^ (k - 1) % 10 = 5 ∧ ¬ c / 10 ^ k % 2 = 1 ∧ c % 10 ^ (k - 1) ≠ 0)) ∨
      (c / 10 ^ (k - 1) % 10 = 5 ∧ c / 10 ^ k % 2 = 1)) ↔
      (5 < c / 10 ^ (k - 1) % 10 ∨
        (c / 10 ^ (k - 1) % 10 = 5 ∧ (c % 10 ^ (k - 1) ≠ 0 ∨ c / 10 ^ k % 2 = 1))) := by
    tauto
  simp only [e]
  split_ifs <;> simp

theorem image_of_units (s : ℕ) (V : ℚ) (n : ℕ) (h : roundedUnits s V = (n : ℤ)) :
    image s V = if 10 ^ (38 + s) ≤ n then none else some (n : ℤ) := by
  have e : ((10 : ℤ) ^ (38 + s) ≤ (n : ℤ)) ↔ 10 ^ (38 + s) ≤ n := by norm_cast
  unfold image
  rw [h]
  simp only [e]

theorem quantized_image (s c : ℕ) (x : ℤ) (hc : 0 < c) :
    (quantized s c x = none → image s (endpointValue c x) = none) ∧
      (∀ r, quantized s c x = some r → ∃ u, image s (endpointValue c x) = some u ∧
        endpointValue r.1 r.2 = (u : ℚ) / (10 : ℚ) ^ s) := by
  have ne : (10 : ℚ) ≠ 0 := by norm_num
  have spos : (0 : ℚ) < (10 : ℚ) ^ s := by positivity
  have big := large_iff c (width c) x (Nat.succ_pos _) (width_le c hc.ne') (lt_width c)
  unfold quantized
  split_ifs with h1 h2 h3 h4
  · have himg : image s (endpointValue c x) = none := by
      unfold image
      rw [ite_eq_left (roundedUnits_of_large s (big.mpr h1))]
    refine ⟨fun _ => himg, ?_⟩
    intro r h
    cases h
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, x = (m : ℤ) - s := ⟨(x + s).toNat, by omega⟩
    have scaled : endpointValue c x * (10 : ℚ) ^ s = ((c * 10 ^ m : ℕ) : ℚ) := by
      unfold endpointValue
      rw [hm, zpow_sub₀ ne, zpow_natCast, zpow_natCast]
      push_cast
      field_simp
    have units : roundedUnits s (endpointValue c x) = ((c * 10 ^ m : ℕ) : ℤ) := by
      unfold roundedUnits
      rw [scaled]
      exact_mod_cast half_even_intCast ((c * 10 ^ m : ℕ) : ℤ)
    have small : ¬ 10 ^ (38 + s) ≤ c * 10 ^ m := by
      intro hbig
      have hq : (10 : ℚ) ^ (38 + s) ≤ endpointValue c x * (10 : ℚ) ^ s := by
        rw [scaled]
        exact_mod_cast hbig
      rw [pow_add] at hq
      exact h1 (big.mp (le_of_mul_le_mul_right hq spos))
    have himg := image_of_units s _ _ units
    rw [ite_eq_right small] at himg
    refine ⟨?_, ?_⟩
    · intro h
      cases h
    intro r h
    cases h
    refine ⟨_, himg, ?_⟩
    rw [eq_div_iff spos.ne', scaled]
    push_cast
    rfl
  all_goals
    obtain ⟨k, hk, hkpos⟩ : ∃ k : ℕ, x = -(k : ℤ) - s ∧ 0 < k :=
      ⟨(-(s : ℤ) - x).toNat, by omega, by omega⟩
    have hto : (-(s : ℤ) - x).toNat = k := by omega
    simp only [hto] at h3 ⊢
    try simp only [hto] at h4
    have kpos : (0 : ℚ) < ((10 ^ k : ℕ) : ℚ) := by positivity
    have scaled : endpointValue c x * (10 : ℚ) ^ s = (c : ℚ) / ((10 ^ k : ℕ) : ℚ) := by
      unfold endpointValue
      rw [hk, zpow_sub₀ ne, zpow_neg, zpow_natCast, zpow_natCast]
      push_cast
      field_simp
  · have lt : c < 10 ^ (k - 1) :=
      lt_of_lt_of_le (lt_width c) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have two : 2 * c < 10 ^ k := by
      have : 10 ^ k = 10 * 10 ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hkpos]
      omega
    have units : roundedUnits s (endpointValue c x) = ((0 : ℕ) : ℤ) := by
      unfold roundedUnits
      rw [scaled]
      have twoq : (2 : ℚ) * (c : ℚ) < ((10 ^ k : ℕ) : ℚ) := by exact_mod_cast two
      simpa using half_even_small (y := (c : ℚ) / ((10 ^ k : ℕ) : ℚ)) (by positivity)
        (by rw [div_lt_iff₀ kpos]; linarith)
    have himg := image_of_units s _ _ units
    rw [ite_eq_right (by have : 0 < 10 ^ (38 + s) := by positivity
                         omega)] at himg
    refine ⟨?_, ?_⟩
    · intro h
      cases h
    intro r h
    cases h
    exact ⟨_, himg, by simp [endpointValue]⟩
  · have units : roundedUnits s (endpointValue c x) = (bumped c k : ℤ) := by
      unfold roundedUnits
      rw [scaled]
      exact bumped_units c k hkpos
    have himg := image_of_units s _ _ units
    rw [ite_eq_left h4] at himg
    refine ⟨fun _ => himg, ?_⟩
    intro r h
    cases h
  · have units : roundedUnits s (endpointValue c x) = (bumped c k : ℤ) := by
      unfold roundedUnits
      rw [scaled]
      exact bumped_units c k hkpos
    have himg := image_of_units s _ _ units
    rw [ite_eq_right h4] at himg
    refine ⟨?_, ?_⟩
    · intro h
      cases h
    intro r h
    cases h
    refine ⟨_, himg, ?_⟩
    unfold endpointValue
    rw [zpow_neg, zpow_natCast]
    push_cast
    rfl

end Feelite.RoundedPowerQuantize
