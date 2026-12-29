import TranscendentalIntervalKernelSpec
import TranscendentalIntervalKernelWidth
import TranscendentalIntervalKernelTicks
import LogSeriesBoundsGrid
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Mathematical core of the `decimal_exp` soundness proof, stated on natural numbers and
reals only. The assembly over the extracted functions supplies the hypotheses.
-/

namespace Feelite.TranscendentalIntervalKernelCore

open Feelite.TranscendentalIntervalKernelMath
open Feelite.TranscendentalIntervalKernelWidth
open Feelite.TranscendentalIntervalKernelTicks
open Feelite.TranscendentalIntervalKernelSpec (V cap halfEven)
open feelite_decnum.fixed_exp_log (LN10 GRID)
open DivisionCorePremises (capacity radix)

/-- Magnitude of the input `c * 10^e`. -/
noncomputable def mag (c : ℕ) (e : ℤ) : ℝ := (c : ℝ) * (10 : ℝ) ^ e

theorem ln10_numeric : 23 * U ≤ 10 * V LN10 ∧ V LN10 + 46 ≤ 3 * U := by
  unfold V U
  decide +kernel

theorem cap_numeric : 1000 * U < cap ∧ 10 ^ 76 + 2 < capacity := by
  unfold U cap capacity radix
  decide +kernel

theorem U_cast : ((U : ℕ) : ℝ) = (10 : ℝ) ^ (100 : ℤ) := by
  unfold U; push_cast; norm_cast

/-! ### The scaled input -/

/-- The two shapes of `scaled_input`'s result. -/
def Scaled (c : ℕ) (e : ℤ) (x : NI) : Prop :=
  (-100 ≤ e ∧ x.lo = c * 10 ^ (100 + e).toNat ∧ x.hi = x.lo) ∨
  (e < -100 ∧ x.lo = c / 10 ^ (-(100 + e)).toNat ∧ x.hi = up c (10 ^ (-(100 + e)).toNat))

theorem mag_mul_U_up {c : ℕ} {e : ℤ} (he : -100 ≤ e) :
    mag c e * U = ((c * 10 ^ (100 + e).toNat : ℕ) : ℝ) := by
  have h : ((100 + e).toNat : ℤ) = 100 + e := Int.toNat_of_nonneg (by omega)
  unfold mag
  rw [U_cast, mul_assoc, ← zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0)]
  push_cast
  rw [← zpow_natCast, h, add_comm]

theorem mag_mul_U_down {c : ℕ} {e : ℤ} (he : e < -100) :
    mag c e * U * ((10 ^ (-(100 + e)).toNat : ℕ) : ℝ) = c := by
  have h : ((-(100 + e)).toNat : ℤ) = -(100 + e) := Int.toNat_of_nonneg (by omega)
  unfold mag
  rw [U_cast]
  push_cast
  rw [← zpow_natCast, h, mul_assoc, mul_assoc, ← zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0),
    ← zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0)]
  have : e + (100 + -(100 + e)) = 0 := by ring
  rw [this, zpow_zero, mul_one]

theorem scaled_facts {c : ℕ} {e : ℤ} {x : NI} (h : Scaled c e x) (hm : mag c e < 100) :
    Encl x (mag c e) ∧ x.lo ≤ x.hi ∧ x.hi ≤ x.lo + 1 ∧ x.hi ≤ 100 * U := by
  have hU := U_posR
  rcases h with ⟨he, hlo, hhi⟩ | ⟨he, hlo, hhi⟩
  · have e1 := mag_mul_U_up (c := c) he
    have hb : ((x.lo : ℕ) : ℝ) ≤ ((100 * U : ℕ) : ℝ) := by
      rw [hlo, ← e1]; push_cast; nlinarith
    have hb' : x.lo ≤ 100 * U := by exact_mod_cast hb
    refine ⟨⟨?_, ?_⟩, by omega, by omega, by omega⟩
    · rw [hlo, e1]
    · rw [hhi, hlo, e1]
  · set t := 10 ^ (-(100 + e)).toNat with ht
    have htpos : 0 < t := by positivity
    have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast htpos
    have e1 := mag_mul_U_down (c := c) he
    rw [← ht] at e1
    have hfl := floor_mul_le c t
    have hup := le_up_mul c htpos
    have hupb : up c t ≤ 100 * U := by
      apply up_le_of_le_mul
      have hUt : (0 : ℝ) < (U : ℝ) * t := mul_pos hU htR
      have : (c : ℝ) ≤ ((100 * U * t : ℕ) : ℝ) := by
        rw [← e1]; push_cast
        nlinarith [mul_le_mul_of_nonneg_right hm.le hUt.le]
      exact_mod_cast this
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [hlo]
      exact le_of_mul_le_mul_right (by rw [e1]; exact hfl) htR
    · rw [hhi]
      exact le_of_mul_le_mul_right (by rw [e1]; exact hup) htR
    · rw [hlo, hhi]; exact floor_le_up c t
    · rw [hlo, hhi]; exact up_le c t
    · rw [hhi]; exact hupb

/-- The product of `scaled_input`'s multiplication fits seven words. -/
theorem scaled_fits {c : ℕ} {e : ℤ} (he : -100 ≤ e) (hm : mag c e < 100) :
    c * 10 ^ (100 + e).toNat < cap := by
  have hU := U_posR
  have e1 := mag_mul_U_up (c := c) he
  have hb : ((c * 10 ^ (100 + e).toNat : ℕ) : ℝ) ≤ ((100 * U : ℕ) : ℝ) := by
    rw [← e1]; push_cast; nlinarith
  have hb' : c * 10 ^ (100 + e).toNat ≤ 100 * U := by exact_mod_cast hb
  have := cap_numeric.1
  omega

/-! ### Range reduction -/

/-- The interval built from the `ln 10` constant. -/
structure Ln10 (L : NI) : Prop where
  lo : L.lo = V LN10
  hi : L.hi = L.lo + 1
  below : (L.lo : ℝ) < Real.log 10 * U
  above : Real.log 10 * U < (L.hi : ℝ)

/-- The state after `k` subtractions of the `ln 10` interval. -/
structure Reduced (x L : NI) (k a b : ℕ) : Prop where
  steps : k * L.hi ≤ x.lo
  lo : a = x.lo - k * L.hi
  hi : b = x.hi - k * L.lo
  stop : a < L.hi

theorem reduced_facts {x L : NI} {k lo hi : ℕ} {r : ℝ} (hL : Ln10 L) (hr : Reduced x L k lo hi)
    (hx : Encl x r) (hxo : x.lo ≤ x.hi) (hxw : x.hi ≤ x.lo + 1) (hxb : x.hi ≤ 100 * U) :
    k ≤ 43 ∧ Encl ⟨lo, hi⟩ (r - k * Real.log 10) ∧ 0 ≤ r - k * Real.log 10 ∧
      r - k * Real.log 10 ≤ 3 ∧ lo ≤ hi ∧ hi ≤ 3 * U ∧ hi ≤ lo + 44 := by
  have hU := U_posR
  have hn := ln10_numeric
  have hUp := U_pos
  have hLlo := hL.lo
  have hLhi := hL.hi
  have hk : k ≤ 43 := by
    by_contra hcon
    have h44 : 44 * L.hi ≤ k * L.hi := Nat.mul_le_mul_right _ (by omega)
    have := hr.steps
    omega
  have hkl : k * L.lo ≤ k * L.hi := Nat.mul_le_mul_left _ (by omega)
  have hsteps := hr.steps
  have hlo := hr.lo
  have hhi := hr.hi
  have hstop := hr.stop
  have hkmul : k * L.hi = k * L.lo + k := by rw [hLhi]; ring
  have hloR : ((lo : ℕ) : ℝ) = (x.lo : ℝ) - k * L.hi := by
    rw [hlo]; push_cast [Nat.cast_sub hsteps]; ring
  have hhiR : ((hi : ℕ) : ℝ) = (x.hi : ℝ) - k * L.lo := by
    have : k * L.lo ≤ x.hi := by omega
    rw [hhi]; push_cast [Nat.cast_sub this]; ring
  have hkR : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hencl : Encl ⟨lo, hi⟩ (r - k * Real.log 10) := by
    constructor
    · show ((lo : ℕ) : ℝ) ≤ (r - k * Real.log 10) * U
      rw [hloR]
      have := hx.1
      nlinarith [hL.above]
    · show (r - k * Real.log 10) * U ≤ ((hi : ℕ) : ℝ)
      rw [hhiR]
      have := hx.2
      nlinarith [hL.below]
  have hle : lo ≤ hi := by omega
  have hw : hi ≤ lo + 44 := by omega
  have h3 : hi ≤ 3 * U := by omega
  have hnn : 0 ≤ r - k * Real.log 10 := by
    have h1 := hencl.1
    have : (0 : ℝ) ≤ ((lo : ℕ) : ℝ) := Nat.cast_nonneg lo
    by_contra hcon
    push Not at hcon
    nlinarith
  have hle3 : r - k * Real.log 10 ≤ 3 := by
    have h1 := hencl.2
    have h3R : ((hi : ℕ) : ℝ) ≤ 3 * U := by exact_mod_cast h3
    have : (r - k * Real.log 10) * U ≤ 3 * U := le_trans h1 h3R
    exact le_of_mul_le_mul_right this hU
  exact ⟨hk, hencl, hnn, hle3, hle, h3, hw⟩

/-! ### The Taylor series -/

theorem series_facts {lo hi : ℕ} {ξ : ℝ} (henc : Encl ⟨lo, hi⟩ ξ) (h0 : 0 ≤ ξ) (h3 : ξ ≤ 3)
    (hle : lo ≤ hi) (hb : hi ≤ 3 * U) (hw : hi ≤ lo + 44) :
    Encl (expReduced ⟨lo, hi⟩ 128) (Real.exp ξ) ∧ U ≤ (expReduced ⟨lo, hi⟩ 128).lo ∧
      (expReduced ⟨lo, hi⟩ 128).lo ≤ (expReduced ⟨lo, hi⟩ 128).hi ∧
      (expReduced ⟨lo, hi⟩ 128).hi ≤ 129 * (5 * U) + 18 ∧
      (expReduced ⟨lo, hi⟩ 128).hi ≤ (expReduced ⟨lo, hi⟩ 128).lo + 69138 := by
  have hE : feelite_decnum.fixed_exp_log.EXP_TERMS.val = 128 := by
    unfold feelite_decnum.fixed_exp_log.EXP_TERMS; rfl
  have hser := LogSeriesBounds.exp_series ξ h0 h3
  simp only [hE] at hser
  have henc' := expReduced_encl (x := ⟨lo, hi⟩) 128 h0 henc hser
  have hwR := expReduced_width (x := ⟨lo, hi⟩) hle hb
  have hwid : (expReduced ⟨lo, hi⟩ 128).hi ≤ (expReduced ⟨lo, hi⟩ 128).lo + 69138 := by
    have h1 : ((hi : ℕ) : ℝ) ≤ (lo : ℝ) + 44 := by exact_mod_cast hw
    have : (((expReduced ⟨lo, hi⟩ 128).hi : ℕ) : ℝ) ≤
        (((expReduced ⟨lo, hi⟩ 128).lo + 69138 : ℕ) : ℝ) := by
      push_cast
      simp only at hwR
      linarith
    exact_mod_cast this
  exact ⟨henc', expReduced_lo_ge _, expReduced_ordered hle, expReduced_hi_le hb, hwid⟩

/-! ### Ticks -/

theorem exp_split (r : ℝ) (k : ℕ) :
    Real.exp r = Real.exp (r - k * Real.log 10) * 10 ^ k := by
  have h : Real.exp (k * Real.log 10) = 10 ^ k := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [← h, ← Real.exp_add]
  congr 1
  ring

theorem exp_hundred : (10 : ℝ) ^ 38 ≤ Real.exp 100 := by
  have h1 : Real.exp 100 = Real.exp 1 ^ 100 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h3 : (2.7 : ℝ) ^ 100 ≤ Real.exp 1 ^ 100 := pow_le_pow_left₀ (by norm_num) h2 100
  have h4 : (10 : ℝ) ^ 38 ≤ (2.7 : ℝ) ^ 100 := by norm_num
  linarith

theorem big_positive {r : ℝ} (h : 100 ≤ r) (s : ℕ) :
    (10 : ℝ) ^ (38 + s) - 1 / 2 ≤ Real.exp r * 10 ^ s := by
  have h1 : Real.exp 100 ≤ Real.exp r := Real.exp_le_exp.mpr h
  have h2 := exp_hundred
  have hs : (0 : ℝ) < (10 : ℝ) ^ s := by positivity
  rw [pow_add]
  nlinarith

theorem big_negative {r : ℝ} (h : 100 ≤ r) {s : ℕ} (hs : s ≤ 38) :
    |((0 : ℕ) : ℝ) - Real.exp (-r) * 10 ^ s| ≤ 2 := by
  have h1 : Real.exp 100 ≤ Real.exp r := Real.exp_le_exp.mpr h
  have h2 := exp_hundred
  have hpos : 0 < Real.exp r := Real.exp_pos r
  have hs' : (10 : ℝ) ^ s ≤ 10 ^ 38 := pow_le_pow_right₀ (by norm_num) hs
  have hs0 : (0 : ℝ) < (10 : ℝ) ^ s := by positivity
  have hle : Real.exp (-r) * 10 ^ s ≤ 1 := by
    rw [Real.exp_neg, inv_mul_le_iff₀ hpos]
    linarith
  have hnn : 0 ≤ Real.exp (-r) * 10 ^ s := by positivity
  rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hnn]
  linarith

theorem many_decades {ξ : ℝ} (h0 : 0 ≤ ξ) {k : ℕ} (hk : 38 ≤ k) (s : ℕ) :
    (10 : ℝ) ^ (38 + s) - 1 / 2 ≤ Real.exp ξ * 10 ^ k * 10 ^ s := by
  have h1 : 1 ≤ Real.exp ξ := Real.one_le_exp h0
  have h2 : (10 : ℝ) ^ 38 ≤ 10 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hs : (0 : ℝ) < (10 : ℝ) ^ s := by positivity
  have hk0 : (0 : ℝ) < (10 : ℝ) ^ k := by positivity
  rw [pow_add]
  nlinarith [mul_le_mul h1 h2 (by positivity) (by linarith : (0 : ℝ) ≤ Real.exp ξ)]

/-- Rounding of a positive result with fewer than 38 reductions. -/
theorem positive_round {m : NI} {ξ τ : ℝ} {k s : ℕ} (henc : Encl m (Real.exp ξ))
    (hk : k ≤ 37) (hs : s ≤ 38) (hw : m.hi ≤ m.lo + 69138)
    (hτ : τ = Real.exp ξ * 10 ^ k * 10 ^ s) :
    (10 ^ (38 + s) ≤ halfEven m.lo (10 ^ (100 - k - s)) → (10 : ℝ) ^ (38 + s) - 1 / 2 ≤ τ) ∧
    (¬ 10 ^ (38 + s) ≤ halfEven m.lo (10 ^ (100 - k - s)) →
      up m.hi (10 ^ (100 - k - s)) - 2 ≤ halfEven m.lo (10 ^ (100 - k - s)) ∧
      m.lo / 10 ^ (100 - k - s) + 2 < capacity ∧
      ∀ j : ℕ, up m.hi (10 ^ (100 - k - s)) - 2 ≤ j → j ≤ m.lo / 10 ^ (100 - k - s) + 2 →
        |(j : ℝ) - τ| ≤ 2) := by
  set t := 10 ^ (100 - k - s) with ht
  have htpos : 0 < t := by positivity
  have hprod : (10 : ℝ) ^ k * 10 ^ s * ((t : ℕ) : ℝ) = U := by
    rw [ht, U_cast]; push_cast
    rw [← pow_add, ← pow_add, ← zpow_natCast]
    congr 1
    push_cast
    omega
  have hτt : τ * t = Real.exp ξ * U := by rw [hτ, ← hprod]; ring
  have hlo : (m.lo : ℝ) ≤ τ * t := by rw [hτt]; exact henc.1
  have hhi : τ * t ≤ (m.hi : ℝ) := by rw [hτt]; exact henc.2
  have ht25 : 10 ^ 25 ≤ t := by rw [ht]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hwt : m.hi ≤ m.lo + t := by omega
  constructor
  · intro h
    have := overflow_justified htpos hlo h
    push_cast at this
    exact this
  · intro h
    have hpref := le_halfEven m.lo t
    have hlim : 10 ^ (38 + s) ≤ 10 ^ 76 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hcap := cap_numeric.2
    refine ⟨low_le_preferred htpos hwt, by omega, ?_⟩
    intro j h1 h2
    exact candidate_within htpos hlo hhi h1 h2

/-- Rounding of the reciprocal for a negative input. -/
theorem negative_round {m : NI} {ξ τ : ℝ} {k s : ℕ} (henc : Encl m (Real.exp ξ))
    (hmlo : U ≤ m.lo) (hmo : m.lo ≤ m.hi) (hw : m.hi ≤ m.lo + 69138)
    (hk : k ≤ 43) (hs : s ≤ 38) (hτ : τ * 10 ^ k = Real.exp (-ξ) * 10 ^ s) :
    0 < m.lo ∧ 0 < m.hi ∧ (divBy ⟨U, U⟩ m).lo < cap ∧ (divBy ⟨U, U⟩ m).hi < cap ∧
      up (divBy ⟨U, U⟩ m).hi (10 ^ (100 + k - s)) - 2 ≤
        halfEven (divBy ⟨U, U⟩ m).lo (10 ^ (100 + k - s)) ∧
      (divBy ⟨U, U⟩ m).lo / 10 ^ (100 + k - s) + 2 < capacity ∧
      ∀ j : ℕ, up (divBy ⟨U, U⟩ m).hi (10 ^ (100 + k - s)) - 2 ≤ j →
        j ≤ (divBy ⟨U, U⟩ m).lo / 10 ^ (100 + k - s) + 2 → |(j : ℝ) - τ| ≤ 2 := by
  set t := 10 ^ (100 + k - s) with ht
  set r := divBy ⟨U, U⟩ m with hr
  have hUp := U_pos
  have hU := U_posR
  have htpos : 0 < t := by positivity
  have hcapn := cap_numeric
  have hmlopos : 0 < m.lo := by omega
  have hmloR : (0 : ℝ) < (m.lo : ℝ) := by exact_mod_cast hmlopos
  have hone : Encl (⟨U, U⟩ : NI) 1 := encl_point U 1 (by simp)
  have hencr : Encl r (1 / Real.exp ξ) :=
    encl_divBy (Real.exp_pos ξ) hmlopos hone henc
  have hrlo : r.lo ≤ U := by
    show U * U / m.hi ≤ U
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right U (hmlo.trans hmo))
  have hrhi : r.hi ≤ U := by
    show up (U * U) m.lo ≤ U
    exact up_le_of_le_mul (Nat.mul_le_mul_left U hmlo)
  have hrw := reciprocal_width hmlo hmo
  have hrwN : r.hi ≤ r.lo + 69140 := by
    have h1 : ((m.hi : ℕ) : ℝ) ≤ (m.lo : ℝ) + 69138 := by exact_mod_cast hw
    have : ((r.hi : ℕ) : ℝ) ≤ ((r.lo + 69140 : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  have ht62 : 10 ^ 62 ≤ t := by rw [ht]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hwt : r.hi ≤ r.lo + t := by omega
  have hprod : ((t : ℕ) : ℝ) * 10 ^ s = U * 10 ^ k := by
    rw [ht, U_cast]; push_cast
    rw [← pow_add, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0)]
    congr 1
    push_cast
    omega
  have hs0 : (0 : ℝ) < (10 : ℝ) ^ s := by positivity
  have hτt : τ * t = 1 / Real.exp ξ * U := by
    have h1 : τ * t * 10 ^ s = 1 / Real.exp ξ * U * 10 ^ s := by
      rw [mul_assoc, hprod, one_div, ← Real.exp_neg]
      calc τ * (U * 10 ^ k) = τ * 10 ^ k * U := by ring
        _ = Real.exp (-ξ) * 10 ^ s * U := by rw [hτ]
        _ = Real.exp (-ξ) * U * 10 ^ s := by ring
    exact mul_right_cancel₀ hs0.ne' h1
  have hlo : (r.lo : ℝ) ≤ τ * t := by rw [hτt]; exact hencr.1
  have hhi : τ * t ≤ (r.hi : ℝ) := by rw [hτt]; exact hencr.2
  have hquot : r.lo / t ≤ 10 ^ 38 := by
    apply Nat.div_le_of_le_mul
    have : U ≤ 10 ^ 62 * 10 ^ 38 := by unfold U; norm_num
    calc r.lo ≤ U := hrlo
      _ ≤ 10 ^ 62 * 10 ^ 38 := this
      _ ≤ t * 10 ^ 38 := Nat.mul_le_mul_right _ ht62
  refine ⟨hmlopos, by omega, by omega, by omega, low_le_preferred htpos hwt, by omega, ?_⟩
  intro j h1 h2
  exact candidate_within htpos hlo hhi h1 h2

end Feelite.TranscendentalIntervalKernelCore
