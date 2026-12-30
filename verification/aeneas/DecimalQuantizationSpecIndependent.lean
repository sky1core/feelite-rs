import DecimalQuantizationSpec
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic

/-!
Independent specification of the required result of `quantize.quantize_fixed`.

The seven caller-supplied rounding modes use the specified scale, not the automatic
scale. A fractional scale is rejected; an integer scale outside [-6111, 6176] is
`INVALID_ARGUMENT`. For supported one-argument forms the scale is 0. Rounding sets
the numeric value, not its printed scale. The evaluator checks the stored range
after applying the selected mode.
* DMN 1.6 Table 77 rows `decimal`, `floor`, `ceiling`, `round up`, `round down`,
  `round half up`, `round half down` with their examples, and note 1 (scale in [−6111..6176]).
* Table 77's `round half down` examples determine the tie direction: toward zero,
  e.g. `round half down(-5.5, 0) = -5`; `round half up(-5.5, 0) = -6`.

The required result is stated on the rational value as a property of the result (greatest,
least, nearest …), not as a quotient/remainder procedure. The output representation
(coefficient, exponent) is not fixed: only the value of the returned pair with the input's sign
is constrained.

Readings taken from mathematics where the sources name a mode without defining it:
`floor`/`ceiling` = greatest/least multiple not above/below n (Table 77 examples
`floor(-1.56, 1) = -1.6`, `ceiling(-1.56, 1) = -1.5`); half-even = nearest multiple, a tie going
to the even multiple of 10^target (Table 77 `decimal(1.5, 0) = 2`, `decimal(2.5, 0) = 2`).

The predicate constrains the rounded value, not a particular coefficient/exponent
pair. The kernel removes decimal padding within its exponent range and canonicalizes
zero; a requested scale does not require adding trailing zeros. The public caller
checks the scale before calling the kernel; this target covers only caller targets
in [-6176, 6111] and quantifies over every signed 64-bit source exponent.
-/

open Aeneas Aeneas.Std feelite_decnum

namespace Feelite.DecimalQuantizationSpecIndependent

abbrev Mode := quantize.RoundingMode

/-! ## Value of the inputs and outputs -/

/-- Little-endian base-2^64 value of a word list. -/
def wordsValue : List Std.U64 → ℕ
  | [] => 0
  | w :: ws => w.val + 2 ^ 64 * wordsValue ws

/-- The value of a `Uint256`. -/
def magnitude (c : Uint256) : ℕ := wordsValue c.val

/-- Agreement with the Verus `magnitude` of decnum/src/lib.rs. -/
theorem magnitude_eq_verus (c : Uint256) (a0 a1 a2 a3 : Std.U64) (h : c.val = [a0, a1, a2, a3]) :
    magnitude c = a0.val + a1.val * 18446744073709551616
      + a2.val * 340282366920938463463374607431768211456
      + a3.val * 6277101735386680763835789423207666416102355444464034512896 := by
  simp only [magnitude, wordsValue, h]
  ring

/-- `(-1)^negative × magnitude(c) × 10^e`. -/
def signedValue (negative : Bool) (c : Uint256) (e : Std.I64) : ℚ :=
  (if negative then -1 else 1) * ((magnitude c : ℚ) * (10 : ℚ) ^ e.val)

/-! ## The required result on rational values

`q` is the grid step `10^target`. -/

/-- `r` is a multiple of `q`. -/
def OnGrid (q r : ℚ) : Prop := ∃ k : ℤ, r = k * q

/-- `b` lies between `a` and `c` (inclusive, either order). -/
def Between (a b c : ℚ) : Prop := min a c ≤ b ∧ b ≤ max a c

/-- `r` is a multiple of `q` nearest to `x`. -/
def Nearest (q x r : ℚ) : Prop := OnGrid q r ∧ ∀ g, OnGrid q g → |x - r| ≤ |x - g|

/-- `r` is the result of rounding `x` to a multiple of `q` in `mode`. -/
def RoundsTo : Mode → ℚ → ℚ → ℚ → Prop
  -- floor: the greatest multiple not above x
  | .Floor, q, x, r => OnGrid q r ∧ r ≤ x ∧ ∀ g, OnGrid q g → g ≤ x → g ≤ r
  -- ceiling: the least multiple not below x
  | .Ceil, q, x, r => OnGrid q r ∧ x ≤ r ∧ ∀ g, OnGrid q g → x ≤ g → r ≤ g
  -- round down: toward zero; the multiple between 0 and x farthest from 0
  | .TowardZero, q, x, r =>
      OnGrid q r ∧ Between 0 r x ∧ ∀ g, OnGrid q g → Between 0 g x → |g| ≤ |r|
  -- round up: away from zero; the multiple with x between 0 and it, nearest to 0
  | .AwayFromZero, q, x, r =>
      OnGrid q r ∧ Between 0 x r ∧ ∀ g, OnGrid q g → Between 0 x g → |r| ≤ |g|
  -- round half up: nearest; on a tie the one farther from zero
  | .HalfUp, q, x, r => Nearest q x r ∧ ∀ g, Nearest q x g → g ≠ r → |g| < |r|
  -- round half down: nearest; on a tie the one nearer to zero
  | .HalfDown, q, x, r => Nearest q x r ∧ ∀ g, Nearest q x g → g ≠ r → |r| < |g|
  -- decimal (half-even): nearest; on a tie the one that is an even multiple of q
  | .HalfEven, q, x, r => Nearest q x r ∧ ∀ g, Nearest q x g → g ≠ r → ∃ k : ℤ, r = (2 * k) * q

/-- The required result for a target exponent `t`: rounding to a multiple of `10^t`. -/
def Required (mode : Mode) (t : ℤ) (x r : ℚ) : Prop := RoundsTo mode ((10 : ℚ) ^ t) x r

/-- Domain of `target`: `-scale` for an integer scale in [-6111, 6176]
(DMN Table 77 note 1), or `0` for the supported one-argument forms. -/
def TargetInDomain (target : Std.I64) : Prop := -6176 ≤ target.val ∧ target.val ≤ 6111

def TargetFor (kernel : DecimalQuantizationSpec.Kernel) : Prop :=
  ∀ (input : fixed_exact.normalized.FixedExactDecimal) (target : I64) (mode : Mode),
    TargetInDomain target →
    ∃ out, kernel input target mode = .ok out ∧
      let actual := DecimalQuantizationSpec.toFixed out
      Required mode target.val (signedValue input.negative input.coefficient input.exponent)
        (signedValue actual.negative actual.coefficient actual.exponent)

def Target : Prop := TargetFor DecimalQuantizationSpec.run

/-! ## The specification determines one value for every input

These lemmas check the specification itself (no reference to the kernel): for every mode, step
`q > 0` and rational `x`, exactly one `r` satisfies `RoundsTo`. -/

section Lemmas

variable {q x r : ℚ}

lemma one_le_abs_sub {k j : ℤ} (h : k ≠ j) : (1 : ℚ) ≤ |(k : ℚ) - j| := by
  have : (1 : ℤ) ≤ |k - j| := Int.one_le_abs (sub_ne_zero.mpr h)
  exact_mod_cast this

/-- Two distinct multiples of `q` are at least `q` apart. -/
lemma grid_sep (hq : 0 < q) {g r : ℚ} (hg : OnGrid q g) (hr : OnGrid q r) (hne : g ≠ r) :
    q ≤ |g - r| := by
  obtain ⟨k, rfl⟩ := hg
  obtain ⟨j, rfl⟩ := hr
  have hkj : k ≠ j := by rintro rfl; exact hne rfl
  have h1 := one_le_abs_sub hkj
  rw [← sub_mul, abs_mul, abs_of_pos hq]
  nlinarith

lemma floor_of (hq : 0 < q) (hr : OnGrid q r) (h1 : r ≤ x) (h2 : x < r + q) :
    RoundsTo .Floor q x r := by
  refine ⟨hr, h1, ?_⟩
  rintro g hg hgx
  by_contra hlt
  push Not at hlt
  have hne : g ≠ r := ne_of_gt hlt
  have := grid_sep hq hg hr hne
  rw [abs_of_pos (by linarith)] at this
  linarith

lemma ceil_of (hq : 0 < q) (hr : OnGrid q r) (h1 : r - q < x) (h2 : x ≤ r) :
    RoundsTo .Ceil q x r := by
  refine ⟨hr, h2, ?_⟩
  rintro g hg hxg
  by_contra hlt
  push Not at hlt
  have hne : g ≠ r := ne_of_lt hlt
  have := grid_sep hq hg hr hne
  rw [abs_of_neg (by linarith)] at this
  linarith

/-- A multiple of `q` within `q/2` of `x` is a nearest multiple. -/
lemma nearest_of (hq : 0 < q) (hr : OnGrid q r) (h : |x - r| ≤ q / 2) : Nearest q x r := by
  refine ⟨hr, fun g hg => ?_⟩
  by_cases hne : g = r
  · rw [hne]
  · have hs := grid_sep hq hg hr hne
    have tri := abs_sub_le g x r
    rw [abs_sub_comm g x] at tri
    linarith

/-- Some multiple of `q` lies within `q/2` of `x`. -/
lemma exists_within_half (hq : 0 < q) (x : ℚ) : ∃ g, OnGrid q g ∧ |x - g| ≤ q / 2 := by
  refine ⟨(round (x / q) : ℤ) * q, ⟨_, rfl⟩, ?_⟩
  have h := abs_sub_round (x / q)
  have : x - (round (x / q) : ℤ) * q = (x / q - round (x / q)) * q := by
    rw [sub_mul, div_mul_cancel₀ x hq.ne']
  rw [this, abs_mul, abs_of_pos hq]
  nlinarith

lemma nearest_le_half (hq : 0 < q) (h : Nearest q x r) : |x - r| ≤ q / 2 := by
  obtain ⟨g, hg, hd⟩ := exists_within_half hq x
  exact le_trans (h.2 g hg) hd

/-- Two distinct nearest multiples are the two ends of a tie: both at distance `q/2`, mirrored
around `x`. -/
lemma tie (hq : 0 < q) {g : ℚ} (hr : Nearest q x r) (hg : Nearest q x g) (hne : g ≠ r) :
    |x - r| = q / 2 ∧ g = 2 * x - r := by
  have hs := grid_sep hq hg.1 hr.1 hne
  have a := nearest_le_half hq hr
  have b := nearest_le_half hq hg
  rcases abs_cases (x - r) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (x - g) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rcases abs_cases (g - r) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
  · constructor <;> linarith

/-- Away from a tie the nearest multiple is the result in every half mode. -/
lemma half_of_strict (hq : 0 < q) (hr : OnGrid q r) (h : |x - r| < q / 2) :
    RoundsTo .HalfUp q x r ∧ RoundsTo .HalfDown q x r ∧ RoundsTo .HalfEven q x r := by
  have hn := nearest_of hq hr h.le
  have none : ∀ g, Nearest q x g → g ≠ r → False := fun g hg hne => by
    have := (tie hq hn hg hne).1
    linarith
  exact ⟨⟨hn, fun g hg hne => (none g hg hne).elim⟩, ⟨hn, fun g hg hne => (none g hg hne).elim⟩,
    ⟨hn, fun g hg hne => (none g hg hne).elim⟩⟩

lemma halfUp_tie (hq : 0 < q) (hr : OnGrid q r) (h : |x - r| = q / 2) (hw : |2 * x - r| < |r|) :
    RoundsTo .HalfUp q x r := by
  have hn := nearest_of hq hr h.le
  refine ⟨hn, fun g hg hne => ?_⟩
  rw [(tie hq hn hg hne).2]
  exact hw

lemma halfDown_tie (hq : 0 < q) (hr : OnGrid q r) (h : |x - r| = q / 2) (hw : |r| < |2 * x - r|) :
    RoundsTo .HalfDown q x r := by
  have hn := nearest_of hq hr h.le
  refine ⟨hn, fun g hg hne => ?_⟩
  rw [(tie hq hn hg hne).2]
  exact hw

lemma halfEven_tie (hq : 0 < q) (k : ℤ) (hr : r = (2 * k) * q) (h : |x - r| = q / 2) :
    RoundsTo .HalfEven q x r := by
  have hn := nearest_of hq ⟨2 * k, by rw [hr]; push_cast; ring⟩ h.le
  exact ⟨hn, fun _ _ _ => ⟨k, hr⟩⟩

lemma towardZero_of_nonneg (hq : 0 < q) (hx : 0 ≤ x) (hr : OnGrid q r) (h1 : r ≤ x)
    (h2 : x < r + q) : RoundsTo .TowardZero q x r := by
  have hf := floor_of hq hr h1 h2
  have r0 : 0 ≤ r := by
    by_contra hneg
    push Not at hneg
    have := grid_sep hq ⟨0, by simp⟩ hr (ne_of_gt hneg)
    rw [zero_sub, abs_neg, abs_of_neg hneg] at this
    linarith
  refine ⟨hr, ⟨by simp [min_eq_left hx, r0], by simp [max_eq_right hx, h1]⟩, ?_⟩
  rintro g hg ⟨hb1, hb2⟩
  rw [min_eq_left hx] at hb1
  rw [max_eq_right hx] at hb2
  rw [abs_of_nonneg hb1, abs_of_nonneg r0]
  exact hf.2.2 g hg hb2

lemma towardZero_of_nonpos (hq : 0 < q) (hx : x ≤ 0) (hr : OnGrid q r) (h1 : r - q < x)
    (h2 : x ≤ r) : RoundsTo .TowardZero q x r := by
  have hc := ceil_of hq hr h1 h2
  have r0 : r ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have := grid_sep hq hr ⟨0, by simp⟩ (ne_of_gt hpos)
    rw [sub_zero, abs_of_pos hpos] at this
    linarith
  refine ⟨hr, ⟨by simp [min_eq_right hx, h2], by simp [max_eq_left hx, r0]⟩, ?_⟩
  rintro g hg ⟨hb1, hb2⟩
  rw [min_eq_right hx] at hb1
  rw [max_eq_left hx] at hb2
  rw [abs_of_nonpos hb2, abs_of_nonpos r0]
  linarith [hc.2.2 g hg hb1]

lemma awayFromZero_of_nonneg (hq : 0 < q) (hx : 0 ≤ x) (hr : OnGrid q r) (h1 : r - q < x)
    (h2 : x ≤ r) : RoundsTo .AwayFromZero q x r := by
  have hc := ceil_of hq hr h1 h2
  have r0 : 0 ≤ r := le_trans hx h2
  refine ⟨hr, ⟨by simp [min_eq_left r0, hx], by simp [max_eq_right r0, h2]⟩, ?_⟩
  rintro g hg ⟨hb1, hb2⟩
  rcases eq_or_lt_of_le hx with hx0 | hxpos
  · -- x = 0: r = 0
    subst hx0
    have : r = 0 := by
      by_contra hne
      have := grid_sep hq hr ⟨0, by simp⟩ hne
      rw [sub_zero, abs_of_nonneg r0] at this
      linarith
    rw [this, abs_zero]
    exact abs_nonneg g
  · have hg0 : x ≤ g := by
      rcases le_total 0 g with h | h
      · rwa [max_eq_right h] at hb2
      · rw [max_eq_left h] at hb2; linarith
    rw [abs_of_nonneg r0, abs_of_nonneg (by linarith)]
    exact hc.2.2 g hg hg0

lemma awayFromZero_of_nonpos (hq : 0 < q) (hx : x ≤ 0) (hr : OnGrid q r) (h1 : r ≤ x)
    (h2 : x < r + q) : RoundsTo .AwayFromZero q x r := by
  have hf := floor_of hq hr h1 h2
  have r0 : r ≤ 0 := le_trans h1 hx
  refine ⟨hr, ⟨by simp [min_eq_right r0, h1], by simp [max_eq_left r0, hx]⟩, ?_⟩
  rintro g hg ⟨hb1, hb2⟩
  rcases eq_or_lt_of_le hx with hx0 | hxneg
  · subst hx0
    have : r = 0 := by
      by_contra hne
      have := grid_sep hq ⟨0, by simp⟩ hr (Ne.symm hne)
      rw [zero_sub, abs_neg, abs_of_nonpos r0] at this
      linarith
    rw [this, abs_zero]
    exact abs_nonneg g
  · have hg0 : g ≤ x := by
      rcases le_total 0 g with h | h
      · rw [min_eq_left h] at hb1; linarith
      · rwa [min_eq_right h] at hb1
    rw [abs_of_nonpos r0, abs_of_nonpos (by linarith)]
    linarith [hf.2.2 g hg hg0]

/-- A value already on the grid is its own result in every mode. -/
theorem roundsTo_self (hq : 0 < q) (mode : Mode) (hx : OnGrid q x) : RoundsTo mode q x x := by
  have hz : |x - x| < q / 2 := by simp; linarith
  cases mode with
  | HalfEven => exact (half_of_strict hq hx hz).2.2
  | HalfUp => exact (half_of_strict hq hx hz).1
  | HalfDown => exact (half_of_strict hq hx hz).2.1
  | AwayFromZero =>
      rcases le_total 0 x with h | h
      · exact awayFromZero_of_nonneg hq h hx (by linarith) le_rfl
      · exact awayFromZero_of_nonpos hq h hx le_rfl (by linarith)
  | TowardZero =>
      rcases le_total 0 x with h | h
      · exact towardZero_of_nonneg hq h hx le_rfl (by linarith)
      · exact towardZero_of_nonpos hq h hx (by linarith) le_rfl
  | Floor => exact floor_of hq hx le_rfl (by linarith)
  | Ceil => exact ceil_of hq hx (by linarith) le_rfl

/-- At most one value satisfies the specification. -/
theorem roundsTo_unique (hq : 0 < q) (mode : Mode) {r₁ r₂ : ℚ}
    (h₁ : RoundsTo mode q x r₁) (h₂ : RoundsTo mode q x r₂) : r₁ = r₂ := by
  cases mode with
  | Floor => exact le_antisymm (h₂.2.2 r₁ h₁.1 h₁.2.1) (h₁.2.2 r₂ h₂.1 h₂.2.1)
  | Ceil => exact le_antisymm (h₁.2.2 r₂ h₂.1 h₂.2.1) (h₂.2.2 r₁ h₁.1 h₁.2.1)
  | TowardZero =>
      have a := h₁.2.2 r₂ h₂.1 h₂.2.1
      have b := h₂.2.2 r₁ h₁.1 h₁.2.1
      obtain ⟨p1, p2⟩ := h₁.2.1
      obtain ⟨s1, s2⟩ := h₂.2.1
      rcases le_total 0 x with hx | hx
      · rw [min_eq_left hx] at p1 s1
        rw [abs_of_nonneg p1, abs_of_nonneg s1] at *
        linarith
      · rw [max_eq_left hx] at p2 s2
        rw [abs_of_nonpos p2, abs_of_nonpos s2] at *
        linarith
  | AwayFromZero =>
      have a := h₁.2.2 r₂ h₂.1 h₂.2.1
      have b := h₂.2.2 r₁ h₁.1 h₁.2.1
      obtain ⟨p1, p2⟩ := h₁.2.1
      obtain ⟨s1, s2⟩ := h₂.2.1
      rcases lt_trichotomy x 0 with hx | hx | hx
      · have hr1 : r₁ ≤ 0 := by
          rcases le_total 0 r₁ with h | h
          · rw [min_eq_left h] at p1; linarith
          · exact h
        have hr2 : r₂ ≤ 0 := by
          rcases le_total 0 r₂ with h | h
          · rw [min_eq_left h] at s1; linarith
          · exact h
        rw [abs_of_nonpos hr1, abs_of_nonpos hr2] at *
        linarith
      · subst hx
        have z1 := h₁.2.2 0 ⟨0, by simp⟩ (by simp [Between])
        have z2 := h₂.2.2 0 ⟨0, by simp⟩ (by simp [Between])
        rw [abs_zero] at z1 z2
        have := abs_nonneg r₁
        have := abs_nonneg r₂
        rw [abs_eq_zero.mp (le_antisymm z1 (abs_nonneg _)),
          abs_eq_zero.mp (le_antisymm z2 (abs_nonneg _))]
      · have hr1 : 0 ≤ r₁ := by
          rcases le_total 0 r₁ with h | h
          · exact h
          · rw [max_eq_left h] at p2; linarith
        have hr2 : 0 ≤ r₂ := by
          rcases le_total 0 r₂ with h | h
          · exact h
          · rw [max_eq_left h] at s2; linarith
        rw [abs_of_nonneg hr1, abs_of_nonneg hr2] at *
        linarith
  | HalfUp =>
      by_contra hne
      have a := h₁.2 r₂ h₂.1 (Ne.symm hne)
      have b := h₂.2 r₁ h₁.1 hne
      linarith
  | HalfDown =>
      by_contra hne
      have a := h₁.2 r₂ h₂.1 (Ne.symm hne)
      have b := h₂.2 r₁ h₁.1 hne
      linarith
  | HalfEven =>
      by_contra hne
      obtain ⟨a, ha⟩ := h₁.2 r₂ h₂.1 (Ne.symm hne)
      obtain ⟨b, hb⟩ := h₂.2 r₁ h₁.1 hne
      have d1 := nearest_le_half hq h₁.1
      have d2 := nearest_le_half hq h₂.1
      have tri := abs_sub_le r₁ x r₂
      rw [abs_sub_comm r₁ x] at tri
      have hab : a ≠ b := by rintro rfl; exact hne (ha.trans hb.symm)
      have h1 := one_le_abs_sub hab
      have : |r₁ - r₂| = 2 * |(a : ℚ) - b| * q := by
        rw [ha, hb, ← sub_mul, abs_mul, abs_of_pos hq, ← mul_sub, abs_mul]
        norm_num
      nlinarith

/-- `k` is within 1 of `y` and does not have the opposite sign. -/
def CloseIndex (y : ℚ) (k : ℤ) : Prop := |y - k| < 1 ∧ (0 ≤ y → 0 ≤ (k : ℚ)) ∧ (y ≤ 0 → (k : ℚ) ≤ 0)

/-- Some value satisfies the specification; it is `k × q` for an index `k` close to `x / q`. -/
theorem roundsTo_exists_index (hq : 0 < q) (mode : Mode) (x : ℚ) :
    ∃ k : ℤ, RoundsTo mode q x (k * q) ∧ CloseIndex (x / q) k := by
  set y := x / q with hy
  have hx : x = y * q := by rw [hy]; field_simp
  set f := ⌊y⌋ with hf
  set c := ⌈y⌉ with hc
  have f1 : (f : ℚ) ≤ y := Int.floor_le y
  have f2 : y < f + 1 := Int.lt_floor_add_one y
  have c1 : y ≤ c := Int.le_ceil y
  have c2 : (c : ℚ) < y + 1 := Int.ceil_lt_add_one y
  have fl1 : (f : ℚ) * q ≤ x := by rw [hx]; nlinarith
  have fl2 : x < f * q + q := by rw [hx]; nlinarith
  have ce1 : (c : ℚ) * q - q < x := by rw [hx]; nlinarith
  have ce2 : x ≤ c * q := by rw [hx]; nlinarith
  have gf : OnGrid q (f * q) := ⟨f, rfl⟩
  have gc : OnGrid q (c * q) := ⟨c, rfl⟩
  -- the two candidates for the half modes: f*q and (f+1)*q
  have gf1 : OnGrid q (((f + 1 : ℤ) : ℚ) * q) := ⟨f + 1, rfl⟩
  have dlo : |x - f * q| = (y - f) * q := by
    rw [hx, ← sub_mul, abs_mul, abs_of_pos hq, abs_of_nonneg (by linarith)]
  have dhi : |x - ((f + 1 : ℤ) : ℚ) * q| = (f + 1 - y) * q := by
    push_cast
    rw [hx, ← sub_mul, abs_mul, abs_of_pos hq, abs_of_nonpos (by linarith)]
    ring
  have pf : CloseIndex y f := ⟨by rw [abs_of_nonneg (by linarith)]; linarith,
    fun h => by
      have : (-1 : ℤ) < f := by exact_mod_cast (show (-1 : ℚ) < f by linarith)
      exact_mod_cast (show (0 : ℤ) ≤ f by omega),
    fun h => by linarith⟩
  have pc : CloseIndex y c := ⟨by rw [abs_of_nonpos (by linarith)]; linarith,
    fun h => by linarith,
    fun h => by
      have : c < 1 := by exact_mod_cast (show (c : ℚ) < 1 by linarith)
      exact_mod_cast (show c ≤ 0 by omega)⟩
  have pf1 : (f : ℚ) < y → CloseIndex y (f + 1) := fun hlt => by
    refine ⟨?_, fun h => ?_, fun h => ?_⟩
    · push_cast; rw [abs_of_nonpos (by linarith)]; linarith
    · push_cast
      have : (-1 : ℤ) < f := by exact_mod_cast (show (-1 : ℚ) < f by linarith)
      exact_mod_cast (show (0 : ℤ) ≤ f + 1 by omega)
    · push_cast
      have : f < 0 := by exact_mod_cast (show (f : ℚ) < 0 by linarith)
      exact_mod_cast (show f + 1 ≤ 0 by omega)
  have half_cases : ∀ m : Mode,
      (|x - f * q| < q / 2 → RoundsTo m q x (f * q)) →
      (|x - ((f + 1 : ℤ) : ℚ) * q| < q / 2 → RoundsTo m q x (((f + 1 : ℤ) : ℚ) * q)) →
      (y - f = 1 / 2 → ∃ k : ℤ, RoundsTo m q x (k * q) ∧ CloseIndex y k) →
      ∃ k : ℤ, RoundsTo m q x (k * q) ∧ CloseIndex y k := by
    intro m hlo hhi htie
    rcases lt_trichotomy (y - f) (1 / 2) with h | h | h
    · exact ⟨f, hlo (by rw [dlo]; nlinarith), pf⟩
    · exact htie h
    · exact ⟨f + 1, hhi (by rw [dhi]; nlinarith), pf1 (by linarith)⟩
  -- in a tie, x is the midpoint of f*q and (f+1)*q
  have tie_lo : y - f = 1 / 2 → |x - f * q| = q / 2 := fun h => by rw [dlo, h]; ring
  have tie_hi : y - f = 1 / 2 → |x - ((f + 1 : ℤ) : ℚ) * q| = q / 2 := fun h => by
    rw [dhi, show (f : ℚ) + 1 - y = 1 / 2 by linarith]; ring
  have mirror_lo : y - f = 1 / 2 → 2 * x - f * q = ((f + 1 : ℤ) : ℚ) * q := fun h => by
    push_cast; rw [hx]; nlinarith
  have mirror_hi : y - f = 1 / 2 → 2 * x - ((f + 1 : ℤ) : ℚ) * q = f * q := fun h => by
    push_cast; rw [hx]; nlinarith
  cases mode with
  | Floor => exact ⟨f, floor_of hq gf fl1 fl2, pf⟩
  | Ceil => exact ⟨c, ceil_of hq gc ce1 ce2, pc⟩
  | TowardZero =>
      rcases le_total 0 x with h | h
      · exact ⟨f, towardZero_of_nonneg hq h gf fl1 fl2, pf⟩
      · exact ⟨c, towardZero_of_nonpos hq h gc ce1 ce2, pc⟩
  | AwayFromZero =>
      rcases le_total 0 x with h | h
      · exact ⟨c, awayFromZero_of_nonneg hq h gc ce1 ce2, pc⟩
      · exact ⟨f, awayFromZero_of_nonpos hq h gf fl1 fl2, pf⟩
  | HalfUp =>
      refine half_cases _ (fun h => (half_of_strict hq gf h).1)
        (fun h => (half_of_strict hq gf1 h).1) (fun ht => ?_)
      rcases le_or_gt 0 x with h | h
      · -- x ≥ 0: f ≥ 0, so (f+1)*q is farther from zero
        have : (0 : ℚ) ≤ f := by
          have : (-1 : ℚ) < f := by nlinarith
          have : (-1 : ℤ) < f := by exact_mod_cast this
          exact_mod_cast (show (0 : ℤ) ≤ f by omega)
        refine ⟨f + 1, halfUp_tie hq gf1 (tie_hi ht) ?_, pf1 (by linarith)⟩
        rw [mirror_hi ht]; push_cast
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        linarith
      · -- x < 0: f + 1 ≤ 0, so f*q is farther from zero
        have : (f : ℚ) + 1 ≤ 0 := by
          have : (f : ℚ) < 0 := by nlinarith
          have : f < 0 := by exact_mod_cast this
          exact_mod_cast (show f + 1 ≤ 0 by omega)
        refine ⟨f, halfUp_tie hq gf (tie_lo ht) ?_, pf⟩
        rw [mirror_lo ht]; push_cast
        rw [abs_of_nonpos (by nlinarith), abs_of_nonpos (by nlinarith)]
        linarith
  | HalfDown =>
      refine half_cases _ (fun h => (half_of_strict hq gf h).2.1)
        (fun h => (half_of_strict hq gf1 h).2.1) (fun ht => ?_)
      rcases le_or_gt 0 x with h | h
      · have : (0 : ℚ) ≤ f := by
          have : (-1 : ℚ) < f := by nlinarith
          have : (-1 : ℤ) < f := by exact_mod_cast this
          exact_mod_cast (show (0 : ℤ) ≤ f by omega)
        refine ⟨f, halfDown_tie hq gf (tie_lo ht) ?_, pf⟩
        rw [mirror_lo ht]; push_cast
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        linarith
      · have : (f : ℚ) + 1 ≤ 0 := by
          have : (f : ℚ) < 0 := by nlinarith
          have : f < 0 := by exact_mod_cast this
          exact_mod_cast (show f + 1 ≤ 0 by omega)
        refine ⟨f + 1, halfDown_tie hq gf1 (tie_hi ht) ?_, pf1 (by linarith)⟩
        rw [mirror_hi ht]; push_cast
        rw [abs_of_nonpos (by nlinarith), abs_of_nonpos (by nlinarith)]
        linarith
  | HalfEven =>
      refine half_cases _ (fun h => (half_of_strict hq gf h).2.2)
        (fun h => (half_of_strict hq gf1 h).2.2) (fun ht => ?_)
      rcases Int.even_or_odd f with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨f, halfEven_tie hq k (by rw [hk]; push_cast; ring) (tie_lo ht), pf⟩
      · exact ⟨f + 1, halfEven_tie hq (k + 1) (by rw [hk]; push_cast; ring) (tie_hi ht), pf1 (by linarith)⟩

/-- The specification is a function of `(mode, q, x)`. -/
theorem roundsTo_existsUnique (hq : 0 < q) (mode : Mode) (x : ℚ) : ∃! r, RoundsTo mode q x r := by
  obtain ⟨k, hr, -⟩ := roundsTo_exists_index hq mode x
  exact ⟨_, hr, fun r' h' => roundsTo_unique hq mode h' hr⟩

end Lemmas

lemma step_pos (t : ℤ) : 0 < (10 : ℚ) ^ t := zpow_pos (by norm_num) t

/-! ## The target is not contradicted by the output type

For every input (any `target`, so in particular every one in the domain) some pair
`(Uint256, I64)` carries the required value with the input's sign. -/

lemma zpow_split {u t : ℤ} (h : u ≤ t) :
    (10 : ℚ) ^ t = ((10 ^ (t - u).toNat : ℕ) : ℚ) * 10 ^ u := by
  have : ((10 ^ (t - u).toNat : ℕ) : ℚ) = (10 : ℚ) ^ (t - u) := by
    rw [Nat.cast_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    norm_num
  rw [this, ← zpow_add₀ (by norm_num)]
  congr 1
  ring

/-- When `target ≤ source` the input is already a multiple of `10^target`. -/
theorem onGrid_of_target_le_source (negative : Bool) (c : Uint256) (s : Std.I64) (t : ℤ)
    (h : t ≤ s.val) : OnGrid ((10 : ℚ) ^ t) (signedValue negative c s) := by
  refine ⟨(if negative then -1 else 1) * (magnitude c : ℤ) * (10 ^ (s.val - t).toNat : ℕ), ?_⟩
  rw [signedValue, zpow_split h]
  split <;> push_cast <;> ring

/-- Hence for `target ≤ source` the required result is the input value itself. -/
theorem required_of_target_le_source (mode : Mode) (negative : Bool) (c : Uint256) (s : Std.I64)
    (t : ℤ) (h : t ≤ s.val) :
    Required mode t (signedValue negative c s) (signedValue negative c s) :=
  roundsTo_self (step_pos t) mode (onGrid_of_target_le_source negative c s t h)

lemma wordsValue_lt (l : List Std.U64) : wordsValue l < 2 ^ (64 * l.length) := by
  induction l with
  | nil => simp [wordsValue]
  | cons w ws ih =>
      have hw : w.val < 2 ^ 64 := by
        exact w.bv.isLt
      have : 2 ^ (64 * (ws.length + 1)) = 2 ^ 64 * 2 ^ (64 * ws.length) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
      simp only [wordsValue, List.length_cons, this]
      generalize 2 ^ (64 * ws.length) = P at ih ⊢
      omega

lemma magnitude_lt (c : Uint256) : magnitude c < 2 ^ 256 := by
  have h := wordsValue_lt c.val
  rw [Array.property] at h
  simpa [magnitude] using h

/-- A `Uint256` with value `n` for `n < 2^256` (little-endian 64-bit words). -/
def ofNat256 (n : ℕ) : Uint256 :=
  Array.from [⟨BitVec.ofNat _ n⟩, ⟨BitVec.ofNat _ (n / 2 ^ 64)⟩, ⟨BitVec.ofNat _ (n / 2 ^ 128)⟩,
    ⟨BitVec.ofNat _ (n / 2 ^ 192)⟩] (by simp)

lemma magnitude_ofNat256 {n : ℕ} (h : n < 2 ^ 256) : magnitude (ofNat256 n) = n := by
  simp [magnitude, ofNat256, wordsValue, UScalar.val]
  omega

/-- Every input has an output pair carrying the required value with the input's sign. -/
theorem required_representable (negative : Bool) (c : Uint256) (s t : Std.I64) (mode : Mode) :
    ∃ (c' : Uint256) (e : Std.I64),
      Required mode t.val (signedValue negative c s) (signedValue negative c' e) := by
  rcases le_or_gt t.val s.val with h | h
  · exact ⟨c, s, required_of_target_le_source mode negative c s t.val h⟩
  · have hq := step_pos t.val
    obtain ⟨k, hr, hk1, hk2, hk3⟩ := roundsTo_exists_index hq mode (signedValue negative c s)
    have hm : (0 : ℚ) ≤ magnitude c := Nat.cast_nonneg _
    have hsplit : (10 : ℚ) ^ s.val / 10 ^ t.val = 10 ^ (s.val - t.val) := by
      rw [zpow_sub₀ (by norm_num)]
    have hle1 : (10 : ℚ) ^ (s.val - t.val) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have hpos : (0 : ℚ) < 10 ^ (s.val - t.val) := zpow_pos (by norm_num) _
    have hy : |signedValue negative c s / 10 ^ t.val| ≤ magnitude c := by
      have : signedValue negative c s / 10 ^ t.val
          = (if negative then -1 else 1) * ((magnitude c : ℚ) * 10 ^ (s.val - t.val)) := by
        rw [signedValue, ← hsplit]; ring
      rw [this]
      split
      · rw [neg_one_mul, abs_neg, abs_of_nonneg (by positivity)]; nlinarith
      · rw [one_mul, abs_of_nonneg (by positivity)]; nlinarith
    have hkq : |(k : ℚ)| < magnitude c + 1 := by
      have := abs_sub_abs_le_abs_sub (k : ℚ) (signedValue negative c s / 10 ^ t.val)
      rw [abs_sub_comm] at this
      linarith
    have hkn : k.natAbs ≤ magnitude c := by
      have : (k.natAbs : ℚ) < magnitude c + 1 := by rwa [Nat.cast_natAbs, Int.cast_abs]
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
    refine ⟨ofNat256 k.natAbs, t, ?_⟩
    have hv : signedValue negative (ofNat256 k.natAbs) t = k * 10 ^ t.val := by
      rw [signedValue, magnitude_ofNat256 (lt_of_le_of_lt hkn (magnitude_lt c)), Nat.cast_natAbs,
        Int.cast_abs]
      cases negative with
      | true =>
          have hx : signedValue true c s / 10 ^ t.val ≤ 0 := by
            apply div_nonpos_of_nonpos_of_nonneg _ hq.le
            rw [signedValue]; simp only [ite_true]; nlinarith [step_pos s.val]
          rw [abs_of_nonpos (hk3 hx)]; simp
      | false =>
          have hx : 0 ≤ signedValue false c s / 10 ^ t.val := by
            apply div_nonneg _ hq.le
            rw [signedValue]; simp only [Bool.false_eq_true, ite_false]; nlinarith [step_pos s.val]
          rw [abs_of_nonneg (hk2 hx)]; simp
    rw [hv]
    exact hr

/-! ## Checks against DMN 1.6 Table 77 and the boundary cases

`Rounded mode n scale r` reads `name(n, scale) = r`: the caller passes `target = -scale`. -/

def Rounded (mode : Mode) (n : ℚ) (scale : ℤ) (r : ℚ) : Prop := Required mode (-scale) n r

theorem rounded_unique {m : Mode} {n : ℚ} {scale : ℤ} {r₁ r₂ : ℚ}
    (h₁ : Rounded m n scale r₁) (h₂ : Rounded m n scale r₂) : r₁ = r₂ :=
  roundsTo_unique (step_pos _) m h₁ h₂

section Examples

-- the boundary checks evaluate `10 ^ 6111` .. `10 ^ 6176` exactly
set_option exponentiation.threshold 7000

-- decimal (HalfEven). `decimal(1/3, 2) = .33` with the exact finite input 0.333.
theorem decimal_0_333 : Rounded .HalfEven 0.333 2 0.33 :=
  (half_of_strict (step_pos _) ⟨33, by norm_num⟩ (by norm_num)).2.2
theorem decimal_1_5 : Rounded .HalfEven 1.5 0 2 :=
  halfEven_tie (step_pos _) 1 (by norm_num) (by norm_num)
theorem decimal_2_5 : Rounded .HalfEven 2.5 0 2 :=
  halfEven_tie (step_pos _) 1 (by norm_num) (by norm_num)
-- half-even ties, both signs
theorem decimal_neg_2_5 : Rounded .HalfEven (-2.5) 0 (-2) :=
  halfEven_tie (step_pos _) (-1) (by norm_num) (by norm_num)
theorem decimal_neg_1_5 : Rounded .HalfEven (-1.5) 0 (-2) :=
  halfEven_tie (step_pos _) (-1) (by norm_num) (by norm_num)
theorem decimal_0_125 : Rounded .HalfEven 0.125 2 0.12 :=
  halfEven_tie (step_pos _) 6 (by norm_num) (by norm_num)
theorem decimal_neg_0_135 : Rounded .HalfEven (-0.135) 2 (-0.14) :=
  halfEven_tie (step_pos _) (-7) (by norm_num) (by norm_num)

-- floor / ceiling
theorem floor_1_5 : Rounded .Floor 1.5 0 1 :=
  floor_of (step_pos _) ⟨1, by norm_num⟩ (by norm_num) (by norm_num)
theorem floor_neg_1_56 : Rounded .Floor (-1.56) 1 (-1.6) :=
  floor_of (step_pos _) ⟨-16, by norm_num⟩ (by norm_num) (by norm_num)
theorem ceiling_1_5 : Rounded .Ceil 1.5 0 2 :=
  ceil_of (step_pos _) ⟨2, by norm_num⟩ (by norm_num) (by norm_num)
theorem ceiling_neg_1_56 : Rounded .Ceil (-1.56) 1 (-1.5) :=
  ceil_of (step_pos _) ⟨-15, by norm_num⟩ (by norm_num) (by norm_num)

-- round up (away from zero)
theorem roundUp_5_5 : Rounded .AwayFromZero 5.5 0 6 :=
  awayFromZero_of_nonneg (step_pos _) (by norm_num) ⟨6, by norm_num⟩ (by norm_num) (by norm_num)
theorem roundUp_neg_5_5 : Rounded .AwayFromZero (-5.5) 0 (-6) :=
  awayFromZero_of_nonpos (step_pos _) (by norm_num) ⟨-6, by norm_num⟩ (by norm_num) (by norm_num)
theorem roundUp_1_121 : Rounded .AwayFromZero 1.121 2 1.13 :=
  awayFromZero_of_nonneg (step_pos _) (by norm_num) ⟨113, by norm_num⟩ (by norm_num) (by norm_num)
theorem roundUp_neg_1_126 : Rounded .AwayFromZero (-1.126) 2 (-1.13) :=
  awayFromZero_of_nonpos (step_pos _) (by norm_num) ⟨-113, by norm_num⟩ (by norm_num) (by norm_num)

-- round down (toward zero)
theorem roundDown_5_5 : Rounded .TowardZero 5.5 0 5 :=
  towardZero_of_nonneg (step_pos _) (by norm_num) ⟨5, by norm_num⟩ (by norm_num) (by norm_num)
theorem roundDown_neg_5_5 : Rounded .TowardZero (-5.5) 0 (-5) :=
  towardZero_of_nonpos (step_pos _) (by norm_num) ⟨-5, by norm_num⟩ (by norm_num) (by norm_num)
theorem roundDown_1_121 : Rounded .TowardZero 1.121 2 1.12 :=
  towardZero_of_nonneg (step_pos _) (by norm_num) ⟨112, by norm_num⟩ (by norm_num) (by norm_num)
theorem roundDown_neg_1_126 : Rounded .TowardZero (-1.126) 2 (-1.12) :=
  towardZero_of_nonpos (step_pos _) (by norm_num) ⟨-112, by norm_num⟩ (by norm_num) (by norm_num)

-- round half up (ties away from zero)
theorem roundHalfUp_5_5 : Rounded .HalfUp 5.5 0 6 :=
  halfUp_tie (step_pos _) ⟨6, by norm_num⟩ (by norm_num) (by norm_num)
theorem roundHalfUp_neg_5_5 : Rounded .HalfUp (-5.5) 0 (-6) :=
  halfUp_tie (step_pos _) ⟨-6, by norm_num⟩ (by norm_num) (by norm_num)
theorem roundHalfUp_1_121 : Rounded .HalfUp 1.121 2 1.12 :=
  (half_of_strict (step_pos _) ⟨112, by norm_num⟩ (by norm_num)).1
theorem roundHalfUp_neg_1_126 : Rounded .HalfUp (-1.126) 2 (-1.13) :=
  (half_of_strict (step_pos _) ⟨-113, by norm_num⟩ (by norm_num)).1
theorem roundHalfUp_0_125 : Rounded .HalfUp 0.125 2 0.13 :=
  halfUp_tie (step_pos _) ⟨13, by norm_num⟩ (by norm_num) (by norm_num)
theorem roundHalfUp_neg_0_125 : Rounded .HalfUp (-0.125) 2 (-0.13) :=
  halfUp_tie (step_pos _) ⟨-13, by norm_num⟩ (by norm_num) (by norm_num)

-- round half down (ties toward zero)
theorem roundHalfDown_5_5 : Rounded .HalfDown 5.5 0 5 :=
  halfDown_tie (step_pos _) ⟨5, by norm_num⟩ (by norm_num) (by norm_num)
theorem roundHalfDown_neg_5_5 : Rounded .HalfDown (-5.5) 0 (-5) :=
  halfDown_tie (step_pos _) ⟨-5, by norm_num⟩ (by norm_num) (by norm_num)
theorem roundHalfDown_1_121 : Rounded .HalfDown 1.121 2 1.12 :=
  (half_of_strict (step_pos _) ⟨112, by norm_num⟩ (by norm_num)).2.1
theorem roundHalfDown_neg_1_126 : Rounded .HalfDown (-1.126) 2 (-1.13) :=
  (half_of_strict (step_pos _) ⟨-113, by norm_num⟩ (by norm_num)).2.1
theorem roundHalfDown_0_125 : Rounded .HalfDown 0.125 2 0.12 :=
  halfDown_tie (step_pos _) ⟨12, by norm_num⟩ (by norm_num) (by norm_num)
theorem roundHalfDown_neg_0_125 : Rounded .HalfDown (-0.125) 2 (-0.12) :=
  halfDown_tie (step_pos _) ⟨-12, by norm_num⟩ (by norm_num) (by norm_num)

-- Other values are rejected (the specification determines the result).
example : ¬ Rounded .HalfEven 2.5 0 3 := fun h => by
  have := rounded_unique h decimal_2_5; norm_num at this
example : ¬ Rounded .HalfEven (-1.5) 0 (-1) := fun h => by
  have := rounded_unique h decimal_neg_1_5; norm_num at this
example : ¬ Rounded .HalfUp (-5.5) 0 (-5) := fun h => by
  have := rounded_unique h roundHalfUp_neg_5_5; norm_num at this
example : ¬ Rounded .HalfDown (-5.5) 0 (-6) := fun h => by
  have := rounded_unique h roundHalfDown_neg_5_5; norm_num at this
example : ¬ Rounded .Floor (-1.56) 1 (-1.5) := fun h => by
  have := rounded_unique h floor_neg_1_56; norm_num at this
example : ¬ Rounded .Ceil (-1.56) 1 (-1.6) := fun h => by
  have := rounded_unique h ceiling_neg_1_56; norm_num at this
example : ¬ Rounded .AwayFromZero (-1.126) 2 (-1.12) := fun h => by
  have := rounded_unique h roundUp_neg_1_126; norm_num at this
example : ¬ Rounded .TowardZero (-1.126) 2 (-1.13) := fun h => by
  have := rounded_unique h roundDown_neg_1_126; norm_num at this

-- A value already on the grid is unchanged in every mode, both signs.
example (m : Mode) : Rounded m 1.12 2 1.12 := roundsTo_self (step_pos _) m ⟨112, by norm_num⟩
example (m : Mode) : Rounded m (-1.12) 2 (-1.12) := roundsTo_self (step_pos _) m ⟨-112, by norm_num⟩
example (m : Mode) : Rounded m 1.12 6176 1.12 := roundsTo_self (step_pos _) m ⟨112 * 10 ^ 6174, by norm_num⟩

-- Zero gives zero in every mode at every scale.
example (m : Mode) (scale : ℤ) : Rounded m 0 scale 0 := roundsTo_self (step_pos _) m ⟨0, by simp⟩

-- Target below source: the input itself (general theorem `required_of_target_le_source`), e.g.
-- 15 (coefficient 15, source 0) at scale 2 and at the largest scale 6176.
example (m : Mode) : Rounded m 15 2 15 := roundsTo_self (step_pos _) m ⟨1500, by norm_num⟩
example (m : Mode) : Rounded m (-15) 6176 (-15) :=
  roundsTo_self (step_pos _) m ⟨-15 * 10 ^ 6176, by norm_num⟩

-- Target far above source: 1.5 and -1.5 at the smallest scale -6111 (target 6111).
section Far
theorem far_floor_pos : Rounded .Floor 1.5 (-6111) 0 :=
  floor_of (step_pos _) ⟨0, by simp⟩ (by norm_num) (by norm_num)
theorem far_ceil_pos : Rounded .Ceil 1.5 (-6111) (10 ^ 6111) :=
  ceil_of (step_pos _) ⟨1, by norm_num⟩ (by norm_num) (by norm_num)
theorem far_up_pos : Rounded .AwayFromZero 1.5 (-6111) (10 ^ 6111) :=
  awayFromZero_of_nonneg (step_pos _) (by norm_num) ⟨1, by norm_num⟩ (by norm_num) (by norm_num)
theorem far_down_pos : Rounded .TowardZero 1.5 (-6111) 0 :=
  towardZero_of_nonneg (step_pos _) (by norm_num) ⟨0, by simp⟩ (by norm_num) (by norm_num)
theorem far_half_pos :
    Rounded .HalfUp 1.5 (-6111) 0 ∧ Rounded .HalfDown 1.5 (-6111) 0 ∧
      Rounded .HalfEven 1.5 (-6111) 0 :=
  half_of_strict (step_pos _) ⟨0, by simp⟩ (by norm_num)
theorem far_floor_neg : Rounded .Floor (-1.5) (-6111) (-10 ^ 6111) :=
  floor_of (step_pos _) ⟨-1, by norm_num⟩ (by norm_num) (by norm_num)
theorem far_ceil_neg : Rounded .Ceil (-1.5) (-6111) 0 :=
  ceil_of (step_pos _) ⟨0, by simp⟩ (by norm_num) (by norm_num)
theorem far_up_neg : Rounded .AwayFromZero (-1.5) (-6111) (-10 ^ 6111) :=
  awayFromZero_of_nonpos (step_pos _) (by norm_num) ⟨-1, by norm_num⟩ (by norm_num) (by norm_num)
theorem far_down_neg : Rounded .TowardZero (-1.5) (-6111) 0 :=
  towardZero_of_nonpos (step_pos _) (by norm_num) ⟨0, by simp⟩ (by norm_num) (by norm_num)
theorem far_half_neg :
    Rounded .HalfUp (-1.5) (-6111) 0 ∧ Rounded .HalfDown (-1.5) (-6111) 0 ∧
      Rounded .HalfEven (-1.5) (-6111) 0 :=
  half_of_strict (step_pos _) ⟨0, by simp⟩ (by norm_num)
end Far

-- Decoding check: coefficient 156 with source -2 and the sign flag is -1.56.
example (e : Std.I64) (he : e.val = -2) :
    signedValue true (ofNat256 156) e = -1.56 := by
  rw [signedValue, magnitude_ofNat256 (by norm_num), he]
  norm_num

end Examples

end Feelite.DecimalQuantizationSpecIndependent
