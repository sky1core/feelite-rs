import TranscendentalIntervalKernelWidth
import TranscendentalIntervalKernelTicks
import LogSeriesBoundsSeries

/-!
Natural-number model of `log_mantissa` and `atanh_twice`, its enclosure of the real
logarithm, and bounds on the endpoints and the width of the result, in grid units.
-/

namespace Feelite.LogIntervalKernelMath

open Finset (range)
open Feelite.TranscendentalIntervalKernelMath
open Feelite.TranscendentalIntervalKernelTicks (up_le_of_le_mul)
open Feelite.LogSeriesBoundsSpec (logPartial)

/-- One iteration of the `atanh_twice` loop on the state `(power, sum)`. -/
def astep (zz : NI) (i : ℕ) (s : NI × NI) : NI × NI :=
  (times s.1 zz, plus s.2 (divWord s.1 (2 * i + 1)))

/-- The loop state `(power, sum)` after `n` iterations. -/
def arun (z zz : NI) : ℕ → NI × NI
  | 0 => (z, ⟨0, 0⟩)
  | n + 1 => astep zz n (arun z zz n)

/-- `atanh_twice` with `terms` loop iterations and its tail correction. -/
def atanhTwice (z : NI) (terms : ℕ) : NI :=
  mulWord ⟨(arun z (times z z) terms).2.lo,
    (arun z (times z z) terms).2.hi + 2 * (arun z (times z z) terms).1.hi⟩ 2

def logMantissa (m : NI) : NI :=
  atanhTwice (divBy (minus m ⟨U, U⟩) (plus ⟨U, U⟩ m)) 112

/-! ### Enclosure -/

theorem arun_encl {z zz : NI} {ζ : ℝ} (h0 : 0 ≤ ζ) (hz : Encl z ζ) (hzz : Encl zz (ζ ^ 2))
    (n : ℕ) :
    Encl (arun z zz n).1 (ζ ^ (2 * n + 1)) ∧
      Encl (arun z zz n).2 (∑ j ∈ range n, ζ ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) := by
  induction n with
  | zero =>
    refine ⟨by simpa [arun] using hz, ?_⟩
    simp [arun, Encl]
  | succ n ih =>
    obtain ⟨hp, hs⟩ := ih
    constructor
    · have h := encl_times (pow_nonneg h0 _) (by positivity) hp hzz
      have e : ζ ^ (2 * n + 1) * ζ ^ 2 = ζ ^ (2 * (n + 1) + 1) := by ring
      rw [e] at h
      exact h
    · have hd := encl_divWord (d := 2 * n + 1) (by omega) hp
      have h := encl_plus hs hd
      rw [Finset.sum_range_succ]
      have e : ζ ^ (2 * n + 1) / (2 * (n : ℝ) + 1) = ζ ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ) := by
        push_cast; rfl
      rw [e]
      exact h

theorem atanhTwice_encl {z : NI} {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1 / 2) (hz : Encl z ζ) :
    Encl (atanhTwice z 112) (Real.log ((1 + ζ) / (1 - ζ))) := by
  have hT : feelite_decnum.fixed_exp_log.LOG_TERMS.val = 112 := by
    unfold feelite_decnum.fixed_exp_log.LOG_TERMS; rfl
  have hser := LogSeriesBounds.log_series ζ h0 h1
  simp only [hT] at hser
  obtain ⟨hlow, hupp⟩ := hser
  unfold logPartial at hlow hupp
  have hzz : Encl (times z z) (ζ ^ 2) := by
    have h := encl_times h0 h0 hz hz
    rwa [← sq] at h
  obtain ⟨⟨_, hph⟩, ⟨hsl, hsh⟩⟩ := arun_encl h0 hz hzz 112
  have hU := U_posR
  have hl := mul_le_mul_of_nonneg_right hlow hU.le
  have hu := mul_le_mul_of_nonneg_right hupp hU.le
  set S : ℝ := ∑ j ∈ range 112, ζ ^ (2 * j + 1) / (2 * (j : ℝ) + 1) with hS
  have hph' : ζ ^ 225 * U ≤ ((arun z (times z z) 112).1.hi : ℝ) := hph
  have hu' : Real.log ((1 + ζ) / (1 - ζ)) * U ≤ (2 * S + 4 * ζ ^ 225) * U := hu
  have hl' : 2 * S * U ≤ Real.log ((1 + ζ) / (1 - ζ)) * U := hl
  constructor
  · simp only [atanhTwice, mulWord]
    push_cast
    linarith
  · simp only [atanhTwice, mulWord]
    push_cast
    linarith

theorem logMantissa_encl {m : NI} {μ : ℝ} (hm : Encl m μ) (h1 : 1 ≤ μ) (h3 : μ ≤ 3) :
    Encl (logMantissa m) (Real.log μ) := by
  have hUp := U_pos
  have hone : Encl (⟨U, U⟩ : NI) 1 := encl_point U 1 (by simp)
  have hnum := encl_minus hm hone h1
  have hden := encl_plus hone hm
  have hz := encl_divBy (by linarith : (0 : ℝ) < 1 + μ)
    (by show 0 < U + m.lo; omega) hnum hden
  have hζ0 : 0 ≤ (μ - 1) / (1 + μ) := div_nonneg (by linarith) (by linarith)
  have hζ1 : (μ - 1) / (1 + μ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have h := atanhTwice_encl hζ0 hζ1 hz
  have e : (1 + (μ - 1) / (1 + μ)) / (1 - (μ - 1) / (1 + μ)) = μ := by
    field_simp
    ring
  rw [e] at h
  exact h

/-! ### Endpoint bounds and widths -/

theorem times_hi_le {a b : NI} (ha : a.hi ≤ U) (hb : b.hi ≤ U) : (times a b).hi ≤ U :=
  up_le_of_le_mul (Nat.mul_le_mul ha hb)

theorem times_lo_le {a b : NI} (ha : a.lo ≤ U) (hb : b.lo ≤ U) : (times a b).lo ≤ U :=
  Nat.div_le_of_le_mul (Nat.mul_le_mul ha hb)

theorem times_width {a b : NI} {wa wb : ℕ} (hal : a.lo ≤ U) (hbh : b.hi ≤ U)
    (ha : a.hi ≤ a.lo + wa) (hb : b.hi ≤ b.lo + wb) :
    (times a b).hi ≤ (times a b).lo + wa + wb + 2 := by
  have hU := U_posR
  have h1 := up_mul_le (a.hi * b.hi) U
  have h2 := lt_floor_succ_mul (a.lo * b.lo) U_pos
  have halR : (a.lo : ℝ) ≤ U := by exact_mod_cast hal
  have hbhR : (b.hi : ℝ) ≤ U := by exact_mod_cast hbh
  have haR : (a.hi : ℝ) ≤ a.lo + wa := by exact_mod_cast ha
  have hbR : (b.hi : ℝ) ≤ b.lo + wb := by exact_mod_cast hb
  have hwa : (0 : ℝ) ≤ wa := Nat.cast_nonneg _
  have hwb : (0 : ℝ) ≤ wb := Nat.cast_nonneg _
  have hbh0 : (0 : ℝ) ≤ b.hi := Nat.cast_nonneg _
  have hal0 : (0 : ℝ) ≤ a.lo := Nat.cast_nonneg _
  have s1 : (a.hi : ℝ) * b.hi ≤ a.lo * b.hi + wa * b.hi :=
    by nlinarith [mul_le_mul_of_nonneg_right haR hbh0]
  have s2 : (a.lo : ℝ) * b.hi ≤ a.lo * b.lo + a.lo * wb :=
    by nlinarith [mul_le_mul_of_nonneg_left hbR hal0]
  have s3 : (wa : ℝ) * b.hi ≤ wa * U := mul_le_mul_of_nonneg_left hbhR hwa
  have s4 : (a.lo : ℝ) * wb ≤ U * wb := mul_le_mul_of_nonneg_right halR hwb
  push_cast at h1 h2
  have key : ((up (a.hi * b.hi) U : ℕ) : ℝ) * U <
      (((a.lo * b.lo / U : ℕ) : ℝ) + wa + wb + 2) * U := by nlinarith
  have hlt := lt_of_mul_lt_mul_right key hU.le
  have : (up (a.hi * b.hi) U : ℕ) < a.lo * b.lo / U + wa + wb + 2 := by exact_mod_cast hlt
  show up (a.hi * b.hi) U ≤ a.lo * b.lo / U + wa + wb + 2
  omega

theorem divWord_width {a : NI} {w d : ℕ} (hd : 0 < d) (ha : a.hi ≤ a.lo + w) :
    (divWord a d).hi ≤ (divWord a d).lo + w + 1 := by
  show up a.hi d ≤ a.lo / d + w + 1
  apply up_le_of_le_mul
  have h := Nat.lt_mul_div_succ a.lo hd
  have hw : w ≤ w * d := Nat.le_mul_of_pos_right w hd
  have e : (a.lo / d + w + 1) * d = d * (a.lo / d + 1) + w * d := by ring
  rw [e]
  omega

theorem divBy_width {a b : NI} {wa wb : ℕ} (hb : U ≤ b.lo) (hbo : b.lo ≤ b.hi)
    (hab : a.lo ≤ b.hi)
    (ha : a.hi ≤ a.lo + wa) (hbw : b.hi ≤ b.lo + wb) :
    (divBy a b).hi ≤ (divBy a b).lo + wa + wb + 2 := by
  have hU := U_posR
  have hUp := U_pos
  have hblo : 0 < b.lo := by omega
  have hbhi : 0 < b.hi := by omega
  have h1 := up_mul_le (a.hi * U) b.lo
  have h2 := lt_floor_succ_mul (a.lo * U) hbhi
  push_cast at h1 h2
  have hbR : (U : ℝ) ≤ b.lo := by exact_mod_cast hb
  have habR : (a.lo : ℝ) ≤ b.hi := by exact_mod_cast hab
  have haR : (a.hi : ℝ) ≤ a.lo + wa := by exact_mod_cast ha
  have hbwR : (b.hi : ℝ) ≤ b.lo + wb := by exact_mod_cast hbw
  have hwa : (0 : ℝ) ≤ wa := Nat.cast_nonneg _
  have hwb : (0 : ℝ) ≤ wb := Nat.cast_nonneg _
  have hbloR : (0 : ℝ) < b.lo := by exact_mod_cast hblo
  have hbhiR : (0 : ℝ) < b.hi := by exact_mod_cast hbhi
  have hal0 : (0 : ℝ) ≤ a.lo := Nat.cast_nonneg _
  set H : ℝ := ((up (a.hi * U) b.lo : ℕ) : ℝ) with hH
  set Lq : ℝ := ((a.lo * U / b.hi : ℕ) : ℝ) with hLq
  set P : ℝ := (b.lo : ℝ) * b.hi with hP
  have hPpos : 0 < P := mul_pos hbloR hbhiR
  -- H * P ≤ a.hi * U * b.hi + P
  have s1 : H * P ≤ (a.hi : ℝ) * U * b.hi + P := by
    have := mul_le_mul_of_nonneg_right h1 hbhiR.le
    rw [hP]; nlinarith
  -- a.lo * U * b.lo < (Lq + 1) * P
  have s2 : (a.lo : ℝ) * U * b.lo < (Lq + 1) * P := by
    have := mul_lt_mul_of_pos_right h2 hbloR
    rw [hP]; nlinarith
  -- a.hi * b.hi ≤ a.lo * b.lo + wa * b.hi + a.lo * wb
  have s3 : (a.hi : ℝ) * b.hi ≤ a.lo * b.lo + wa * b.hi + a.lo * wb := by
    nlinarith [mul_le_mul_of_nonneg_right haR hbhiR.le, mul_le_mul_of_nonneg_left hbwR hal0]
  have s4 : (U : ℝ) * (wa * b.hi) ≤ wa * P := by
    rw [hP]; nlinarith [mul_le_mul_of_nonneg_right hbR (mul_nonneg hwa hbhiR.le)]
  have s5 : (U : ℝ) * (a.lo * wb) ≤ wb * P := by
    have t1 : (U : ℝ) * a.lo ≤ b.lo * b.hi := mul_le_mul hbR habR hal0 hbloR.le
    rw [hP]; nlinarith [mul_le_mul_of_nonneg_right t1 hwb]
  have s6 : (a.hi : ℝ) * U * b.hi ≤ a.lo * U * b.lo + wa * P + wb * P := by
    have := mul_le_mul_of_nonneg_left s3 hU.le
    nlinarith
  have key : H * P < (Lq + wa + wb + 2) * P := by nlinarith
  have hlt := lt_of_mul_lt_mul_right key hPpos.le
  have : (up (a.hi * U) b.lo : ℕ) < a.lo * U / b.hi + wa + wb + 2 := by
    rw [hH, hLq] at hlt; exact_mod_cast hlt
  show up (a.hi * U) b.lo ≤ a.lo * U / b.hi + wa + wb + 2
  omega

/-! ### The series loop -/

theorem arun_fits {z zz : NI} (hzlo : z.lo ≤ U) (hzhi : z.hi ≤ U) (hzzlo : zz.lo ≤ U)
    (hzzhi : zz.hi ≤ U) (n : ℕ) :
    (arun z zz n).1.lo ≤ U ∧ (arun z zz n).1.hi ≤ U ∧
      (arun z zz n).2.lo ≤ n * U ∧ (arun z zz n).2.hi ≤ n * (U + 1) := by
  induction n with
  | zero => exact ⟨hzlo, hzhi, by simp [arun], by simp [arun]⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨times_lo_le h1 hzzlo, times_hi_le h2 hzzhi, ?_, ?_⟩
    · show (arun z zz n).2.lo + (arun z zz n).1.lo / (2 * n + 1) ≤ (n + 1) * U
      have := Nat.div_le_self (arun z zz n).1.lo (2 * n + 1)
      have e : (n + 1) * U = n * U + U := by ring
      omega
    · show (arun z zz n).2.hi + up (arun z zz n).1.hi (2 * n + 1) ≤ (n + 1) * (U + 1)
      have h5 := up_le (arun z zz n).1.hi (2 * n + 1)
      have h6 := Nat.div_le_self (arun z zz n).1.hi (2 * n + 1)
      have e : (n + 1) * (U + 1) = n * (U + 1) + (U + 1) := by ring
      omega

theorem arun_width {z zz : NI} {wz wzz : ℕ} (hzlo : z.lo ≤ U) (hzhi : z.hi ≤ U)
    (hzzlo : zz.lo ≤ U) (hzzhi : zz.hi ≤ U) (hzw : z.hi ≤ z.lo + wz)
    (hzzw : zz.hi ≤ zz.lo + wzz) (n : ℕ) :
    (arun z zz n).1.hi ≤ (arun z zz n).1.lo + (wz + n * (wzz + 2)) ∧
      (arun z zz n).2.hi ≤ (arun z zz n).2.lo + n * (wz + n * (wzz + 2) + 1) := by
  induction n with
  | zero => exact ⟨by simpa [arun] using hzw, by simp [arun]⟩
  | succ n ih =>
    obtain ⟨hp, hs⟩ := ih
    obtain ⟨hplo, _, _, _⟩ := arun_fits hzlo hzhi hzzlo hzzhi n
    constructor
    · have h := times_width (a := (arun z zz n).1) (b := zz) hplo hzzhi hp hzzw
      show (times (arun z zz n).1 zz).hi ≤ (times (arun z zz n).1 zz).lo + _
      have e : wz + (n + 1) * (wzz + 2) = wz + n * (wzz + 2) + wzz + 2 := by ring
      omega
    · have h := divWord_width (a := (arun z zz n).1) (d := 2 * n + 1) (by omega) hp
      show (arun z zz n).2.hi + (divWord (arun z zz n).1 (2 * n + 1)).hi ≤
        (arun z zz n).2.lo + (divWord (arun z zz n).1 (2 * n + 1)).lo + _
      have e : (n + 1) * (wz + (n + 1) * (wzz + 2) + 1) =
          n * (wz + n * (wzz + 2) + 1) + (wz + n * (wzz + 2) + 1) + (n + 1) * (wzz + 2) := by
        ring
      omega

/-- The power shrinks by the factor four in every iteration. -/
theorem power_hi {z zz : NI} (hzlo : z.lo ≤ U) (hzhi : z.hi ≤ U) (hzzlo : zz.lo ≤ U)
    (hzzhi : zz.hi ≤ U) (hquarter : (zz.hi : ℝ) ≤ U / 4 + 4) (n : ℕ) :
    (((arun z zz n).1.hi : ℕ) : ℝ) ≤ U / 4 ^ n + 7 := by
  have hU := U_posR
  induction n with
  | zero =>
    have : (z.hi : ℝ) ≤ U := by exact_mod_cast hzhi
    simp only [arun, pow_zero, div_one]
    linarith
  | succ n ih =>
    obtain ⟨_, hpU, _, _⟩ := arun_fits hzlo hzhi hzzlo hzzhi n
    have hpR : (((arun z zz n).1.hi : ℕ) : ℝ) ≤ U := by exact_mod_cast hpU
    have hp0 : (0 : ℝ) ≤ (((arun z zz n).1.hi : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 := up_mul_le ((arun z zz n).1.hi * zz.hi) U
    push_cast at h1
    have hmul : (((arun z zz n).1.hi : ℕ) : ℝ) * zz.hi ≤
        (((arun z zz n).1.hi : ℕ) : ℝ) * (U / 4 + 4) := mul_le_mul_of_nonneg_left hquarter hp0
    have hstep : ((up ((arun z zz n).1.hi * zz.hi) U : ℕ) : ℝ) * U ≤
        ((((arun z zz n).1.hi : ℕ) : ℝ) / 4 + 5) * U := by nlinarith
    have hle := le_of_mul_le_mul_right hstep hU
    have e : (U : ℝ) / 4 ^ (n + 1) = U / 4 ^ n / 4 := by rw [pow_succ, div_mul_eq_div_div]
    show ((up ((arun z zz n).1.hi * zz.hi) U : ℕ) : ℝ) ≤ U / 4 ^ (n + 1) + 7
    rw [e]
    linarith

/-! ### The mantissa in `[1, 2)` -/

/-- The argument of the series for a mantissa `m`. -/
def zOf (m : NI) : NI := divBy (minus m ⟨U, U⟩) (plus ⟨U, U⟩ m)

theorem U_even : ∃ h, U = 2 * h ∧ 8 ≤ h := ⟨U / 2, by unfold U; norm_num, by unfold U; norm_num⟩

theorem zOf_bounds {m : NI} (h1 : U ≤ m.lo) (h2 : m.lo ≤ m.hi) (hw : m.hi ≤ m.lo + 2)
    (hlt : m.lo < 2 * U) :
    (zOf m).lo ≤ U ∧ 2 * (zOf m).hi ≤ U + 4 ∧ (zOf m).hi ≤ (zOf m).lo + 6 := by
  obtain ⟨h, hh, h8⟩ := U_even
  refine ⟨?_, ?_, ?_⟩
  · show (m.lo - U) * U / (U + m.hi) ≤ U
    apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul_right U (by omega)
  · have hup : up ((m.hi - U) * U) (U + m.lo) ≤ h + 2 := by
      apply up_le_of_le_mul
      have a1 : m.hi - U ≤ 2 * h + 1 := by omega
      have a2 : 4 * h ≤ U + m.lo := by omega
      calc (m.hi - U) * U ≤ (2 * h + 1) * U := Nat.mul_le_mul_right U a1
        _ = (2 * h + 1) * (2 * h) := by rw [← hh]
        _ ≤ (h + 2) * (4 * h) := by nlinarith
        _ ≤ (h + 2) * (U + m.lo) := Nat.mul_le_mul_left _ a2
    show 2 * up ((m.hi - U) * U) (U + m.lo) ≤ U + 4
    omega
  · have := divBy_width (a := minus m ⟨U, U⟩) (b := plus ⟨U, U⟩ m) (wa := 2) (wb := 2)
      (by show U ≤ U + m.lo; omega) (by show U + m.lo ≤ U + m.hi; omega)
      (by show m.lo - U ≤ U + m.hi; omega) (by show m.hi - U ≤ m.lo - U + 2; omega)
      (by show U + m.hi ≤ U + m.lo + 2; omega)
    exact this

theorem square_bounds {z : NI} (hlo : z.lo ≤ U) (hhi : 2 * z.hi ≤ U + 4) (hw : z.hi ≤ z.lo + 6) :
    (times z z).lo ≤ U ∧ (times z z).hi ≤ U ∧ (times z z).hi ≤ (times z z).lo + 14 ∧
      (((times z z).hi : ℕ) : ℝ) ≤ U / 4 + 4 := by
  have hU := U_posR
  have h16 := sixteen_le_U
  have h4 : 4 ≤ U := by unfold U; norm_num
  have hzU : z.hi ≤ U := by omega
  refine ⟨times_lo_le hlo hlo, times_hi_le hzU hzU, ?_, ?_⟩
  · have := times_width (a := z) (b := z) (wa := 6) (wb := 6) hlo hzU hw hw
    omega
  · have h1 := up_mul_le (z.hi * z.hi) U
    push_cast at h1
    have hzR : (2 : ℝ) * z.hi ≤ U + 4 := by exact_mod_cast hhi
    have hz0 : (0 : ℝ) ≤ z.hi := Nat.cast_nonneg _
    have hsq : (z.hi : ℝ) * z.hi ≤ (U / 2 + 2) * (U / 2 + 2) :=
      mul_le_mul (by linarith) (by linarith) hz0 (by linarith)
    have hstep : ((up (z.hi * z.hi) U : ℕ) : ℝ) * U ≤ ((U : ℝ) / 4 + 4) * U := by nlinarith
    exact le_of_mul_le_mul_right hstep hU

theorem power_hi_nat {z zz : NI} (hzlo : z.lo ≤ U) (hzhi : z.hi ≤ U) (hzzlo : zz.lo ≤ U)
    (hzzhi : zz.hi ≤ U) (hquarter : (zz.hi : ℝ) ≤ U / 4 + 4) (n : ℕ) :
    (arun z zz n).1.hi * 4 ^ n ≤ U + 7 * 4 ^ n := by
  have h := power_hi hzlo hzhi hzzlo hzzhi hquarter n
  have hpos : (0 : ℝ) < 4 ^ n := by positivity
  have h2 := mul_le_mul_of_nonneg_right h hpos.le
  rw [add_mul, div_mul_cancel₀ _ hpos.ne'] at h2
  exact_mod_cast h2

/-- Endpoint and width bounds of the logarithm of a mantissa in `[1, 2)`. -/
theorem logMantissa_bounds {m : NI} (h1 : U ≤ m.lo) (h2 : m.lo ≤ m.hi) (hw : m.hi ≤ m.lo + 2)
    (hlt : m.lo < 2 * U) :
    (logMantissa m).hi ≤ 230 * U ∧ (logMantissa m).hi ≤ (logMantissa m).lo + 10 ^ 34 := by
  obtain ⟨hzlo, hzhi, hzw⟩ := zOf_bounds h1 h2 hw hlt
  obtain ⟨hzzlo, hzzhi, hzzw, hq⟩ := square_bounds hzlo hzhi hzw
  have hUp := U_pos
  have h16 : 112 ≤ U := by unfold U; norm_num
  have hzU : (zOf m).hi ≤ U := by omega
  obtain ⟨_, hpU, _, hsU⟩ := arun_fits hzlo hzU hzzlo hzzhi 112
  obtain ⟨_, hsw⟩ := arun_width hzlo hzU hzzlo hzzhi hzw hzzw 112
  have hp := power_hi_nat hzlo hzU hzzlo hzzhi hq 112
  have hnum : U + 7 * 4 ^ 112 ≤ 10 ^ 33 * 4 ^ 112 := by unfold U; decide +kernel
  have hpN : (arun (zOf m) (times (zOf m) (zOf m)) 112).1.hi ≤ 10 ^ 33 :=
    Nat.le_of_mul_le_mul_right (hp.trans hnum) (Nat.pow_pos (by norm_num))
  constructor
  · show 2 * ((arun (zOf m) (times (zOf m) (zOf m)) 112).2.hi +
      2 * (arun (zOf m) (times (zOf m) (zOf m)) 112).1.hi) ≤ 230 * U
    omega
  · show 2 * ((arun (zOf m) (times (zOf m) (zOf m)) 112).2.hi +
      2 * (arun (zOf m) (times (zOf m) (zOf m)) 112).1.hi) ≤
      2 * (arun (zOf m) (times (zOf m) (zOf m)) 112).2.lo + 10 ^ 34
    have e : 112 * (6 + 112 * (14 + 2) + 1) = 201488 := by norm_num
    rw [e] at hsw
    have : (10 : ℕ) ^ 34 = 10 * 10 ^ 33 := by norm_num
    have h33 : 201488 ≤ 10 ^ 33 := by norm_num
    omega

/-! ### Halving -/

/-- The mantissa after `n` halvings of the exact mantissa `m0`. -/
structure Halved (m0 m : NI) (n : ℕ) : Prop where
  lo : U ≤ m.lo
  ord : m.lo ≤ m.hi
  width : m.hi ≤ m.lo + 2
  count : m.lo * 2 ^ n ≤ m0.lo
  encl : ∀ μ : ℝ, Encl m0 μ → Encl m (μ / 2 ^ n)

theorem halved_zero {a : ℕ} (h : U ≤ a) : Halved ⟨a, a⟩ ⟨a, a⟩ 0 :=
  ⟨h, le_refl _, by show a ≤ a + 2; omega, by simp, fun μ hμ => by simpa using hμ⟩

theorem halved_step {m0 m : NI} {n : ℕ} (h : Halved m0 m n) (hge : 2 * U ≤ m.lo) :
    Halved m0 (divWord m 2) (n + 1) := by
  obtain ⟨hlo, hord, hwidth, hcount, hencl⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show U ≤ m.lo / 2
    omega
  · show m.lo / 2 ≤ up m.hi 2
    exact (Nat.div_le_div_right hord).trans (floor_le_up _ _)
  · show up m.hi 2 ≤ m.lo / 2 + 2
    apply up_le_of_le_mul
    omega
  · show m.lo / 2 * 2 ^ (n + 1) ≤ m0.lo
    have : m.lo / 2 * 2 ^ (n + 1) = m.lo / 2 * 2 * 2 ^ n := by ring
    rw [this]
    exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self m.lo 2)).trans hcount
  · intro μ hμ
    have h := encl_divWord (d := 2) (by norm_num) (hencl μ hμ)
    have e : μ / 2 ^ n / ((2 : ℕ) : ℝ) = μ / 2 ^ (n + 1) := by
      rw [pow_succ, div_mul_eq_div_div]; norm_num
    rw [e] at h
    exact h

theorem halved_count {m0 m : NI} {n : ℕ} (h : Halved m0 m n) (hm0 : m0.lo < 10 * U) : n ≤ 3 := by
  by_contra hn
  have h4 : 2 ^ 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : U * 2 ^ n ≤ m.lo * 2 ^ n := Nat.mul_le_mul_right _ h.lo
  have h2 := h.count
  have h3 : U * 2 ^ 4 ≤ U * 2 ^ n := Nat.mul_le_mul_left _ h4
  omega

end Feelite.LogIntervalKernelMath
