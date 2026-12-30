import DivisionHalfEven

/-!
The result that `**` with an integer exponent requires for a positive exact power.

For the exact power `q` and the rounding scale `s`, the result is `q` rounded half-even to a
multiple of `10^-s`. The operation overflows when the magnitude before rounding or the
magnitude of the rounded value is at least `10^38`. `image` is the rounded value in units of
`10^-s`, or `none` for an overflow; any value between two values of equal image has that image.
-/

namespace Feelite.RoundedPowerSpec

open Feelite.DivisionSpec (roundHalfEven)
open Feelite.DivisionProof (half_even_intCast)

/-- The half-even rounding of `q` at scale `s`, counted in units of `10^-s`. -/
def roundedUnits (s : ℕ) (q : ℚ) : ℤ := roundHalfEven (q * (10 : ℚ) ^ s)

/-- The value of `q` rounded half-even at scale `s`. -/
def rounded (s : ℕ) (q : ℚ) : ℚ := (roundedUnits s q : ℚ) / (10 : ℚ) ^ s

/-- The magnitude before rounding or after rounding at `s` is at least `10^38`. -/
def Overflows (s : ℕ) (q : ℚ) : Prop :=
  (10 : ℚ) ^ 38 ≤ |q| ∨ (10 : ℚ) ^ 38 ≤ |rounded s q|

/-- The rounded units of a power that does not overflow, and `none` for one that does. -/
def image (s : ℕ) (q : ℚ) : Option ℤ :=
  if (10 : ℤ) ^ (38 + s) ≤ roundedUnits s q then none else some (roundedUnits s q)

theorem roundHalfEven_mono {x y : ℚ} (h : x ≤ y) : roundHalfEven x ≤ roundHalfEven y := by
  have hfl : x.floor ≤ y.floor := Int.floor_mono h
  unfold roundHalfEven
  dsimp only
  split_ifs with h1 h2 h2
  · exact hfl
  · omega
  · rcases lt_or_eq_of_le hfl with hlt | heq
    · omega
    · exfalso
      have hc : ((x.floor : ℤ) : ℚ) = ((y.floor : ℤ) : ℚ) := by rw [heq]
      rw [not_or] at h1
      obtain ⟨h1a, h1b⟩ := h1
      rcases h2 with h2 | ⟨h2a, h2b⟩
      · apply h1a; linarith
      · apply h1b
        refine ⟨by linarith [not_lt.mp h1a], ?_⟩
        rw [heq]; exact h2b
  · omega

theorem roundedUnits_mono (s : ℕ) {x y : ℚ} (h : x ≤ y) : roundedUnits s x ≤ roundedUnits s y :=
  roundHalfEven_mono (mul_le_mul_of_nonneg_right h (by positivity))

theorem roundedUnits_nonneg (s : ℕ) {q : ℚ} (h : 0 ≤ q) : 0 ≤ roundedUnits s q := by
  have := roundedUnits_mono s h
  simpa [roundedUnits, show roundHalfEven (0 : ℚ) = 0 from by
    simpa using half_even_intCast 0] using this

/-- A power of at least `10^38` rounds to at least `10^(38+s)` units. -/
theorem roundedUnits_of_large (s : ℕ) {q : ℚ} (h : (10 : ℚ) ^ 38 ≤ q) :
    (10 : ℤ) ^ (38 + s) ≤ roundedUnits s q := by
  have hm : (((10 : ℤ) ^ (38 + s) : ℤ) : ℚ) ≤ q * (10 : ℚ) ^ s := by
    push_cast
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have := roundHalfEven_mono hm
  rwa [half_even_intCast] at this

/-- For a positive power, `image` is `none` exactly when the operation overflows. -/
theorem image_none_iff (s : ℕ) {q : ℚ} (hq : 0 < q) : image s q = none ↔ Overflows s q := by
  have hpos : (0 : ℚ) < (10 : ℚ) ^ s := by positivity
  have hunits : (0 : ℚ) ≤ (roundedUnits s q : ℚ) := by
    exact_mod_cast roundedUnits_nonneg s hq.le
  have key : (10 : ℤ) ^ (38 + s) ≤ roundedUnits s q ↔ (10 : ℚ) ^ 38 ≤ rounded s q := by
    unfold rounded
    rw [le_div_iff₀ hpos, ← pow_add]
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  unfold image Overflows
  rw [abs_of_pos hq, abs_of_nonneg (show (0 : ℚ) ≤ rounded s q from div_nonneg hunits hpos.le)]
  constructor
  · intro h
    by_cases hc : (10 : ℤ) ^ (38 + s) ≤ roundedUnits s q
    · exact Or.inr (key.mp hc)
    · simp [hc] at h
  · rintro (h | h)
    · simp [roundedUnits_of_large s h]
    · simp [key.mpr h]

/-- Two endpoints with the same image give that image to every value between them. -/
theorem image_between (s : ℕ) {lo q hi : ℚ} (hlo : lo ≤ q) (hhi : q ≤ hi)
    (h : image s lo = image s hi) : image s q = image s lo := by
  have h1 := roundedUnits_mono s hlo
  have h2 := roundedUnits_mono s hhi
  unfold image at h ⊢
  by_cases a : (10 : ℤ) ^ (38 + s) ≤ roundedUnits s lo
  · have b : (10 : ℤ) ^ (38 + s) ≤ roundedUnits s q := le_trans a h1
    simp [a, b]
  · by_cases c : (10 : ℤ) ^ (38 + s) ≤ roundedUnits s hi
    · simp [a, c] at h
    · rw [ite_eq_right (fun x => absurd x a), ite_eq_right (fun x => absurd x c),
        Option.some.injEq] at h
      have e : roundedUnits s q = roundedUnits s lo := by omega
      rw [e]

end Feelite.RoundedPowerSpec
