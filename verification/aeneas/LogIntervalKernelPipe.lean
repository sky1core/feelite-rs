import LogIntervalKernelMath
import TranscendentalIntervalKernelCore

/-!
The chain of mathematical facts of `decimal_log`: the exact mantissa in `[1, 10)`, the
halved mantissa in `[1, 2)`, the enclosure of the logarithm, and the rounding window.
-/

namespace Feelite.LogIntervalKernelPipe

open DivisionCorePremises (capacity)
open TranscendentalIntervalKernelMath
open TranscendentalIntervalKernelSpec (V cap halfEven)
open TranscendentalIntervalKernelTicks (candidate_within low_le_preferred)
open TranscendentalIntervalKernelCore (mag Ln10 ln10_numeric U_cast)
open LogIntervalKernelMath

/-- The interval built from the stored constant `LN2`. -/
structure Ln2 (L : NI) : Prop where
  hi : L.hi = L.lo + 1
  below : (L.lo : ℝ) < Real.log 2 * U
  above : Real.log 2 * U < (L.hi : ℝ)

theorem Ln2.small {L : NI} (h : Ln2 L) : L.hi ≤ U := by
  have h1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hU := U_posR
  have h2 : (L.lo : ℝ) < U := by nlinarith [h.below]
  have h3 : L.lo < U := by exact_mod_cast h2
  have := h.hi
  omega

/-! ### The exact mantissa -/

theorem mantissa_facts {c d : ℕ} (hd1 : 1 ≤ d) (hlow : 10 ^ (d - 1) ≤ c) (hupp : c < 10 ^ d)
    (hd : d ≤ 101) :
    U ≤ c * 10 ^ (101 - d) ∧ c * 10 ^ (101 - d) < 10 * U ∧
      Encl ⟨c * 10 ^ (101 - d), c * 10 ^ (101 - d)⟩ ((c : ℝ) / 10 ^ (d - 1)) ∧
      1 ≤ (c : ℝ) / 10 ^ (d - 1) ∧ (c : ℝ) / 10 ^ (d - 1) < 10 := by
  have hU1 : U = 10 ^ (d - 1) * 10 ^ (101 - d) := by
    unfold U; rw [← pow_add]; congr 1; omega
  have hU2 : 10 * U = 10 ^ d * 10 ^ (101 - d) := by
    have e : d + (101 - d) = 100 + 1 := by omega
    unfold U; rw [← pow_add, e, pow_succ]; ring
  have hp : 0 < 10 ^ (101 - d) := by positivity
  have hq : (0 : ℝ) < (10 : ℝ) ^ (d - 1) := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hU1]; exact Nat.mul_le_mul_right _ hlow
  · rw [hU2]; exact Nat.mul_lt_mul_of_pos_right hupp hp
  · apply encl_point
    have hUR : (U : ℝ) = (10 : ℝ) ^ (d - 1) * (10 : ℝ) ^ (101 - d) := by
      rw [hU1]; push_cast; rfl
    rw [hUR]; push_cast; field_simp
  · rw [le_div_iff₀ hq, one_mul]; exact_mod_cast hlow
  · rw [div_lt_iff₀ hq]
    have h1 : (c : ℝ) < (10 : ℝ) ^ d := by exact_mod_cast hupp
    have e : (10 : ℝ) ^ d = 10 * 10 ^ (d - 1) := by
      rw [← pow_succ']; congr 1; omega
    linarith

theorem value_split {c d : ℕ} {e : ℤ} (hd1 : 1 ≤ d) :
    mag c e = (c : ℝ) / 10 ^ (d - 1) * (10 : ℝ) ^ (e + d - 1) := by
  unfold mag
  have h : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
  have hq : (10 : ℝ) ^ (d - 1) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hq, mul_assoc, ← zpow_natCast (10 : ℝ) (d - 1),
    ← zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0), h]
  congr 2
  ring

theorem log_split {c d : ℕ} {e : ℤ} (hd1 : 1 ≤ d) (hc : 0 < c) :
    Real.log (mag c e) = ((e + d - 1 : ℤ) : ℝ) * Real.log 10 + Real.log ((c : ℝ) / 10 ^ (d - 1)) := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hμ : (c : ℝ) / 10 ^ (d - 1) ≠ 0 := by positivity
  rw [value_split hd1, Real.log_mul hμ (by positivity), Real.log_zpow]
  ring

theorem exact_of_one {c d : ℕ} {e : ℤ} (hd1 : 1 ≤ d) (hlow : 10 ^ (d - 1) ≤ c)
    (hupp : c < 10 ^ d) (hd : d ≤ 101) (h : mag c e = 1) :
    e + d - 1 = 0 ∧ c * 10 ^ (101 - d) = U := by
  obtain ⟨_, _, henc, h1, h10⟩ := mantissa_facts hd1 hlow hupp hd
  rw [value_split hd1] at h
  set μ : ℝ := (c : ℝ) / 10 ^ (d - 1) with hμ
  have hD : e + d - 1 = 0 := by
    by_contra hne
    have hz0 : (0 : ℝ) < (10 : ℝ) ^ (e + d - 1) := by positivity
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hz : (10 : ℝ) ^ (e + d - 1) ≤ 1 / 10 := by
        calc (10 : ℝ) ^ (e + d - 1) ≤ (10 : ℝ) ^ (-1 : ℤ) :=
              zpow_le_zpow_right₀ (by norm_num) (by omega)
          _ = 1 / 10 := by norm_num
      generalize (10 : ℝ) ^ (e + d - 1) = z at h hz hz0
      nlinarith [mul_lt_mul_of_pos_right h10 hz0]
    · have hz : (10 : ℝ) ≤ (10 : ℝ) ^ (e + d - 1) := by
        calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℤ) := by norm_num
          _ ≤ (10 : ℝ) ^ (e + d - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      generalize (10 : ℝ) ^ (e + d - 1) = z at h hz hz0
      nlinarith [mul_le_mul_of_nonneg_right h1 hz0.le]
  refine ⟨hD, ?_⟩
  rw [hD, zpow_zero, mul_one] at h
  have hU := U_posR
  have h2 : ((c * 10 ^ (101 - d) : ℕ) : ℝ) = U := by
    have := henc.1
    have := henc.2
    rw [h] at *
    simp only at *
    linarith
  exact_mod_cast h2

theorem one_of_exact {c d : ℕ} {e : ℤ} (hd1 : 1 ≤ d) (hlow : 10 ^ (d - 1) ≤ c)
    (hupp : c < 10 ^ d) (hd : d ≤ 101) (hD : e + d - 1 = 0) (ha : c * 10 ^ (101 - d) = U) :
    mag c e = 1 := by
  obtain ⟨_, _, henc, _, _⟩ := mantissa_facts hd1 hlow hupp hd
  have hU := U_posR
  rw [value_split hd1, hD, zpow_zero, mul_one]
  have h1 := henc.1
  have h2 := henc.2
  simp only [ha] at h1 h2
  have : (c : ℝ) / 10 ^ (d - 1) * U = 1 * U := by linarith
  exact mul_right_cancel₀ hU.ne' this

/-! ### After the halving loop -/

/-- `ln (mantissa)` plus the halvings: the logarithm of the exact mantissa. -/
def residual (m L2 : NI) (n : ℕ) : NI := plus (logMantissa m) (mulWord L2 n)

/-- The magnitude of the logarithm as built by `log_interval`. -/
def logValue (m L2 L10 : NI) (n : ℕ) (D : ℤ) : NI :=
  if D < 0 then minus (mulWord L10 D.natAbs) (residual m L2 n)
  else plus (mulWord L10 D.natAbs) (residual m L2 n)

theorem fits_cap : 2 ^ 64 * (3 * U) + 233 * U < cap := by
  unfold U cap DivisionCorePremises.radix; decide +kernel

theorem window_numeric : 2 ^ 66 * U / 10 ^ 62 + 2 < capacity := by
  unfold U capacity; decide +kernel

theorem residual_facts {c d : ℕ} {m L2 : NI} {n : ℕ} (hd1 : 1 ≤ d)
    (hlow : 10 ^ (d - 1) ≤ c) (hupp : c < 10 ^ d) (hd : d ≤ 101)
    (hm : Halved ⟨c * 10 ^ (101 - d), c * 10 ^ (101 - d)⟩ m n) (hlt : m.lo < 2 * U)
    (h2 : Ln2 L2) :
    n ≤ 3 ∧ m.hi ≤ 3 * U ∧ (logMantissa m).lo ≤ (logMantissa m).hi ∧
      (logMantissa m).hi ≤ 230 * U ∧
      Encl (residual m L2 n) (Real.log ((c : ℝ) / 10 ^ (d - 1))) ∧
      (residual m L2 n).lo ≤ (residual m L2 n).hi ∧ (residual m L2 n).hi ≤ 233 * U ∧
      (residual m L2 n).hi ≤ (residual m L2 n).lo + (10 ^ 34 + 3) := by
  obtain ⟨hU1, h10U, henc0, hμ1, hμ10⟩ := mantissa_facts hd1 hlow hupp hd
  have hn := halved_count hm h10U
  have hUp := U_pos
  have hU := U_posR
  have h16 : 112 ≤ U := by unfold U; norm_num
  have hencm := hm.encl _ henc0
  set μ0 : ℝ := (c : ℝ) / 10 ^ (d - 1) with hμ0
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hmlo : (U : ℝ) ≤ m.lo := by exact_mod_cast hm.lo
  have hmhi : (m.hi : ℝ) ≤ 3 * U := by
    have : m.hi ≤ 3 * U := by have := hm.width; omega
    exact_mod_cast this
  have hμ1' : 1 ≤ μ0 / 2 ^ n := by
    have := hencm.1
    have h3 : (1 : ℝ) * U ≤ μ0 / 2 ^ n * U := by linarith
    exact le_of_mul_le_mul_right h3 hU
  have hμ3 : μ0 / 2 ^ n ≤ 3 := by
    have := hencm.2
    have h3 : μ0 / 2 ^ n * U ≤ 3 * U := by linarith
    exact le_of_mul_le_mul_right h3 hU
  have hL := logMantissa_encl hencm hμ1' hμ3
  obtain ⟨hLhi, hLw⟩ := logMantissa_bounds hm.lo hm.ord hm.width hlt
  have hLord : (logMantissa m).lo ≤ (logMantissa m).hi := by
    have : ((logMantissa m).lo : ℝ) ≤ (logMantissa m).hi := hL.1.trans hL.2
    exact_mod_cast this
  have h2enc : Encl L2 (Real.log 2) := ⟨h2.below.le, h2.above.le⟩
  have hR := encl_plus hL (encl_mulWord n h2enc)
  have hlog : Real.log (μ0 / 2 ^ n) + n * Real.log 2 = Real.log μ0 := by
    have hμ0pos : (0 : ℝ) < μ0 := by linarith
    rw [Real.log_div hμ0pos.ne' hpow.ne', Real.log_pow]
    ring
  rw [hlog] at hR
  have h2s := h2.small
  have h2h := h2.hi
  have hmul1 : n * L2.hi ≤ 3 * U := Nat.mul_le_mul hn h2s
  have hmul2 : n * L2.hi ≤ n * L2.lo + 3 := by
    rw [h2h, Nat.mul_add, Nat.mul_one]; omega
  have hmul3 : n * L2.lo ≤ n * L2.hi := Nat.mul_le_mul_left _ (by omega)
  refine ⟨hn, by have := hm.width; omega, hLord, hLhi, hR, ?_, ?_, ?_⟩
  · show (logMantissa m).lo + n * L2.lo ≤ (logMantissa m).hi + n * L2.hi
    omega
  · show (logMantissa m).hi + n * L2.hi ≤ 233 * U
    omega
  · show (logMantissa m).hi + n * L2.hi ≤ (logMantissa m).lo + n * L2.lo + (10 ^ 34 + 3)
    omega

theorem width_numeric : 2 ^ 64 + (10 ^ 34 + 3) ≤ 10 ^ 62 := by decide +kernel

theorem magnitude_numeric : 2 ^ 64 * (3 * U) + 233 * U ≤ 2 ^ 66 * U := by
  unfold U; decide +kernel

/-- Everything the assembly of `log_interval` and `decimal_log` needs after the halving
loop. `D = e + d - 1` is the decimal exponent of the input `c * 10^e` with `d` digits. -/
theorem value_facts {c d : ℕ} {e : ℤ} {m L2 L10 : NI} {n s : ℕ} (hd1 : 1 ≤ d)
    (hlow : 10 ^ (d - 1) ≤ c) (hupp : c < 10 ^ d) (hd : d ≤ 101)
    (hm : Halved ⟨c * 10 ^ (101 - d), c * 10 ^ (101 - d)⟩ m n) (hlt : m.lo < 2 * U)
    (h2 : Ln2 L2) (h10 : Ln10 L10) (hk : (e + d - 1).natAbs < 2 ^ 64) (hs : s ≤ 38) :
    (mulWord L10 (e + d - 1).natAbs).lo ≤ (mulWord L10 (e + d - 1).natAbs).hi ∧
    (mulWord L10 (e + d - 1).natAbs).hi ≤ 2 ^ 64 * (3 * U) ∧
    Encl (logValue m L2 L10 n (e + d - 1)) |Real.log (mag c e)| ∧
    Real.log (mag c e) =
      (if e + d - 1 < 0 then -|Real.log (mag c e)| else |Real.log (mag c e)|) ∧
    up (logValue m L2 L10 n (e + d - 1)).hi (10 ^ (100 - s)) - 2 ≤
      halfEven (logValue m L2 L10 n (e + d - 1)).lo (10 ^ (100 - s)) ∧
    (logValue m L2 L10 n (e + d - 1)).lo / 10 ^ (100 - s) + 2 < capacity ∧
    (∀ j : ℕ, up (logValue m L2 L10 n (e + d - 1)).hi (10 ^ (100 - s)) - 2 ≤ j →
      j ≤ (logValue m L2 L10 n (e + d - 1)).lo / 10 ^ (100 - s) + 2 →
      |(j : ℝ) - |Real.log (mag c e)| * 10 ^ s| ≤ 2) ∧
    ((logValue m L2 L10 n (e + d - 1)).hi = 0 → Real.log (mag c e) = 0) := by
  obtain ⟨_, _, _, _, hR, hRord, hRhi, hRw⟩ := residual_facts hd1 hlow hupp hd hm hlt h2
  obtain ⟨_, _, _, hμ1, hμ10⟩ := mantissa_facts hd1 hlow hupp hd
  have hU := U_posR
  have hUp := U_pos
  have hc : 0 < c := Nat.lt_of_lt_of_le (by positivity) hlow
  have hlog := log_split (e := e) hd1 hc
  set D : ℤ := e + d - 1 with hD
  set k : ℕ := D.natAbs with hkdef
  set ρ : ℝ := Real.log ((c : ℝ) / 10 ^ (d - 1)) with hρ
  set ℓ : ℝ := Real.log 10 with hℓ
  have hρ0 : 0 ≤ ρ := Real.log_nonneg hμ1
  have hρℓ : ρ < ℓ := Real.log_lt_log (by linarith) hμ10
  have hℓ0 : 0 < ℓ := by linarith
  have hB : Encl (mulWord L10 k) (k * ℓ) := encl_mulWord k ⟨h10.below.le, h10.above.le⟩
  have hn10 := ln10_numeric
  have hL10hi : L10.hi ≤ 3 * U := by have := h10.lo; have := h10.hi; omega
  have hBord : (mulWord L10 k).lo ≤ (mulWord L10 k).hi := by
    show k * L10.lo ≤ k * L10.hi
    exact Nat.mul_le_mul_left _ (by have := h10.hi; omega)
  have hBhi : (mulWord L10 k).hi ≤ 2 ^ 64 * (3 * U) := by
    show k * L10.hi ≤ 2 ^ 64 * (3 * U)
    exact Nat.mul_le_mul hk.le hL10hi
  have hBw : (mulWord L10 k).hi ≤ (mulWord L10 k).lo + k := by
    show k * L10.hi ≤ k * L10.lo + k
    rw [h10.hi, Nat.mul_add, Nat.mul_one]
  have hkR : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  -- the enclosed magnitude, the sign, the width and the upper endpoint
  have hmain : Encl (logValue m L2 L10 n D) |Real.log (mag c e)| ∧
      Real.log (mag c e) = (if D < 0 then -|Real.log (mag c e)| else |Real.log (mag c e)|) ∧
      (logValue m L2 L10 n D).hi ≤ (logValue m L2 L10 n D).lo + (k + (10 ^ 34 + 3)) ∧
      (logValue m L2 L10 n D).hi ≤ 2 ^ 64 * (3 * U) + 233 * U := by
    by_cases hneg : D < 0
    · have hkD : ((k : ℤ) : ℝ) = -(D : ℝ) := by
        have : (k : ℤ) = -D := by omega
        rw [this]; push_cast; ring
      have hkD' : (D : ℝ) = -(k : ℝ) := by
        have : ((k : ℤ) : ℝ) = (k : ℝ) := by push_cast; ring
        linarith
      have hk1 : (1 : ℝ) ≤ k := by
        have : 1 ≤ k := by omega
        exact_mod_cast this
      have hle : ρ ≤ k * ℓ := hρℓ.le.trans (le_mul_of_one_le_left hℓ0.le hk1)
      have hval : Real.log (mag c e) = -(k * ℓ - ρ) := by rw [hlog, hkD']; ring
      have habs : |Real.log (mag c e)| = k * ℓ - ρ := by
        rw [hval, abs_neg, abs_of_nonneg (by linarith)]
      have henc := encl_minus hB hR hle
      simp only [logValue, hneg, ↓reduceIte]
      refine ⟨by rw [habs]; exact henc, by rw [habs, hval], ?_, ?_⟩
      · show (mulWord L10 k).hi - (residual m L2 n).lo ≤
          (mulWord L10 k).lo - (residual m L2 n).hi + (k + (10 ^ 34 + 3))
        omega
      · show (mulWord L10 k).hi - (residual m L2 n).lo ≤ 2 ^ 64 * (3 * U) + 233 * U
        omega
    · have hkD' : (D : ℝ) = (k : ℝ) := by
        have : (k : ℤ) = D := by omega
        rw [← this]; push_cast; ring
      have hval : Real.log (mag c e) = k * ℓ + ρ := by rw [hlog, hkD']
      have hnn : 0 ≤ k * ℓ + ρ := add_nonneg (mul_nonneg hkR hℓ0.le) hρ0
      have habs : |Real.log (mag c e)| = k * ℓ + ρ := by rw [hval, abs_of_nonneg hnn]
      have henc := encl_plus hB hR
      simp only [logValue, hneg, ↓reduceIte]
      refine ⟨by rw [habs]; exact henc, by rw [habs, hval], ?_, ?_⟩
      · show (mulWord L10 k).hi + (residual m L2 n).hi ≤
          (mulWord L10 k).lo + (residual m L2 n).lo + (k + (10 ^ 34 + 3))
        omega
      · show (mulWord L10 k).hi + (residual m L2 n).hi ≤ 2 ^ 64 * (3 * U) + 233 * U
        omega
  obtain ⟨henc, hsign, hw, hhi⟩ := hmain
  set v := logValue m L2 L10 n D with hv
  set lam : ℝ := |Real.log (mag c e)| with hlam
  have hvord : v.lo ≤ v.hi := by
    have : (v.lo : ℝ) ≤ v.hi := henc.1.trans henc.2
    exact_mod_cast this
  have ht62 : 10 ^ 62 ≤ 10 ^ (100 - s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have htpos : 0 < 10 ^ (100 - s) := by positivity
  have hwn := width_numeric
  have hwt : v.hi ≤ v.lo + 10 ^ (100 - s) := by omega
  have hmag := magnitude_numeric
  have hquot : v.lo / 10 ^ (100 - s) ≤ 2 ^ 66 * U / 10 ^ 62 :=
    calc v.lo / 10 ^ (100 - s) ≤ v.lo / 10 ^ 62 := Nat.div_le_div_left ht62 (by positivity)
      _ ≤ 2 ^ 66 * U / 10 ^ 62 := Nat.div_le_div_right (hvord.trans (hhi.trans hmag))
  have hwin := window_numeric
  have hprod : lam * 10 ^ s * ((10 ^ (100 - s) : ℕ) : ℝ) = lam * U := by
    have hUs : (U : ℝ) = (10 : ℝ) ^ s * (10 : ℝ) ^ (100 - s) := by
      have h : s + (100 - s) = 100 := Nat.add_sub_cancel' (hs.trans (by decide))
      rw [← pow_add, h]; simp only [U, Nat.cast_pow, Nat.cast_ofNat]
    rw [hUs]; push_cast; ring
  refine ⟨hBord, hBhi, henc, hsign, low_le_preferred htpos hwt,
    lt_of_le_of_lt (Nat.add_le_add_right hquot 2) hwin, ?_, ?_⟩
  · intro j h1 h2
    exact candidate_within htpos (by rw [hprod]; exact henc.1) (by rw [hprod]; exact henc.2) h1 h2
  · intro hzero
    have h1 : lam * U ≤ 0 := by
      have := henc.2
      rw [hzero] at this
      simpa using this
    have h2 : lam ≤ 0 := by
      by_contra hpos
      push Not at hpos
      exact absurd h1 (not_le.mpr (mul_pos hpos hU))
    have h3 : lam = 0 := le_antisymm h2 (abs_nonneg _)
    exact abs_eq_zero.mp h3

#print axioms value_facts
#print axioms exact_of_one

end Feelite.LogIntervalKernelPipe
