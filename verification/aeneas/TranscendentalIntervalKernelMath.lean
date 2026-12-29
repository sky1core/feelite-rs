import LogSeriesBoundsSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Integer model of the directed decimal intervals in `fixed_exp_log`.
Endpoints are natural numbers in units of 10^-100.
-/

namespace Feelite.TranscendentalIntervalKernelMath

/-- The decimal grid: one unit is 10^-100. -/
def U : ℕ := 10 ^ 100

theorem U_pos : 0 < U := by unfold U; positivity

theorem U_posR : (0 : ℝ) < (U : ℝ) := by exact_mod_cast U_pos

structure NI where
  lo : ℕ
  hi : ℕ

/-- `i` encloses the real number `r`, both endpoints in grid units. -/
def Encl (i : NI) (r : ℝ) : Prop := (i.lo : ℝ) ≤ r * U ∧ r * U ≤ (i.hi : ℝ)

/-- A quotient rounded up: the floor plus one when the remainder is nonzero. -/
def up (a d : ℕ) : ℕ := a / d + if a % d = 0 then 0 else 1

theorem floor_mul_le (a d : ℕ) : ((a / d : ℕ) : ℝ) * d ≤ a := by
  exact_mod_cast Nat.div_mul_le_self a d

theorem lt_floor_succ_mul (a : ℕ) {d : ℕ} (hd : 0 < d) :
    (a : ℝ) < (((a / d : ℕ) : ℝ) + 1) * d := by
  have h := Nat.lt_mul_div_succ a hd
  calc (a : ℝ) < (d : ℝ) * (((a / d : ℕ) : ℝ) + 1) := by exact_mod_cast h
    _ = _ := by ring

theorem up_le (a d : ℕ) : up a d ≤ a / d + 1 := by
  unfold up; split_ifs <;> omega

theorem floor_le_up (a d : ℕ) : a / d ≤ up a d := by
  unfold up; omega

theorem le_up_mul (a : ℕ) {d : ℕ} (hd : 0 < d) : (a : ℝ) ≤ (up a d : ℝ) * d := by
  unfold up
  split_ifs with h
  · have e : d * (a / d) = a := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)
    have e2 : (d : ℝ) * ((a / d : ℕ) : ℝ) = a := by exact_mod_cast e
    simp only [add_zero]
    linarith
  · have := lt_floor_succ_mul a hd
    push_cast
    linarith

theorem up_mul_le (a d : ℕ) : (up a d : ℝ) * d ≤ a + d := by
  have h1 := floor_mul_le a d
  have h2 : (up a d : ℝ) ≤ ((a / d : ℕ) : ℝ) + 1 := by exact_mod_cast up_le a d
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

def plus (a b : NI) : NI := ⟨a.lo + b.lo, a.hi + b.hi⟩
def minus (a b : NI) : NI := ⟨a.lo - b.hi, a.hi - b.lo⟩
def mulWord (a : NI) (n : ℕ) : NI := ⟨n * a.lo, n * a.hi⟩
def divWord (a : NI) (d : ℕ) : NI := ⟨a.lo / d, up a.hi d⟩
def times (a b : NI) : NI := ⟨a.lo * b.lo / U, up (a.hi * b.hi) U⟩
def divBy (a b : NI) : NI := ⟨a.lo * U / b.hi, up (a.hi * U) b.lo⟩

theorem encl_point (n : ℕ) (r : ℝ) (h : (n : ℝ) = r * U) : Encl ⟨n, n⟩ r :=
  ⟨h.le, h.ge⟩

theorem encl_plus {a b : NI} {r t : ℝ} (ha : Encl a r) (hb : Encl b t) :
    Encl (plus a b) (r + t) := by
  obtain ⟨hal, hah⟩ := ha
  obtain ⟨hbl, hbh⟩ := hb
  constructor <;> simp only [plus] <;> push_cast <;> linarith

theorem encl_minus {a b : NI} {r t : ℝ} (ha : Encl a r) (hb : Encl b t) (htr : t ≤ r) :
    Encl (minus a b) (r - t) := by
  obtain ⟨hal, hah⟩ := ha
  obtain ⟨hbl, hbh⟩ := hb
  have hU := U_posR
  constructor
  · simp only [minus]
    rcases Nat.le_total a.lo b.hi with h | h
    · rw [Nat.sub_eq_zero_of_le h]
      have : 0 ≤ (r - t) * (U : ℝ) := mul_nonneg (by linarith) hU.le
      simpa using this
    · rw [Nat.cast_sub h]
      linarith
  · simp only [minus]
    have h : b.lo ≤ a.hi := by
      have : (b.lo : ℝ) ≤ a.hi := by nlinarith
      exact_mod_cast this
    rw [Nat.cast_sub h]
    linarith

theorem encl_mulWord {a : NI} {r : ℝ} (n : ℕ) (ha : Encl a r) :
    Encl (mulWord a n) (n * r) := by
  obtain ⟨hal, hah⟩ := ha
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  constructor <;> simp only [mulWord] <;> push_cast <;> nlinarith

theorem encl_divWord {a : NI} {r : ℝ} {d : ℕ} (hd : 0 < d) (ha : Encl a r) :
    Encl (divWord a d) (r / d) := by
  obtain ⟨hal, hah⟩ := ha
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have e : r / d * (U : ℝ) = r * U / d := by ring
  constructor
  · simp only [divWord]
    rw [e, le_div_iff₀ hdR]
    linarith [floor_mul_le a.lo d]
  · simp only [divWord]
    rw [e, div_le_iff₀ hdR]
    linarith [le_up_mul a.hi hd]

theorem encl_times {a b : NI} {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (ha : Encl a r) (hb : Encl b t) : Encl (times a b) (r * t) := by
  obtain ⟨hal, hah⟩ := ha
  obtain ⟨hbl, hbh⟩ := hb
  have hU := U_posR
  have hrU : 0 ≤ r * (U : ℝ) := mul_nonneg hr hU.le
  have htU : 0 ≤ t * (U : ℝ) := mul_nonneg ht hU.le
  constructor
  · have h1 := floor_mul_le (a.lo * b.lo) U
    have h2 : (a.lo : ℝ) * b.lo ≤ r * U * (t * U) :=
      mul_le_mul hal hbl (Nat.cast_nonneg _) hrU
    have h3 : ((a.lo * b.lo / U : ℕ) : ℝ) * U ≤ r * t * U * U := by
      push_cast at h1
      nlinarith
    simp only [times]
    exact le_of_mul_le_mul_right h3 hU
  · have h1 := le_up_mul (a.hi * b.hi) U_pos
    have h2 : r * U * (t * U) ≤ (a.hi : ℝ) * b.hi :=
      mul_le_mul hah hbh htU (Nat.cast_nonneg _)
    have h3 : r * t * U * U ≤ (up (a.hi * b.hi) U : ℝ) * U := by
      push_cast at h1
      nlinarith
    simp only [times]
    exact le_of_mul_le_mul_right h3 hU

theorem encl_divBy {a b : NI} {r t : ℝ} (ht : 0 < t) (hb0 : 0 < b.lo)
    (ha : Encl a r) (hb : Encl b t) : Encl (divBy a b) (r / t) := by
  obtain ⟨hal, hah⟩ := ha
  obtain ⟨hbl, hbh⟩ := hb
  have hU := U_posR
  have hbloR : (0 : ℝ) < b.lo := by exact_mod_cast hb0
  have htU : 0 < t * (U : ℝ) := mul_pos ht hU
  have hbhiR : (0 : ℝ) < b.hi := lt_of_lt_of_le htU hbh
  have e : r / t * (U : ℝ) = r * U * U / (t * U) := by
    field_simp
  constructor
  · simp only [divBy]
    have h1 := floor_mul_le (a.lo * U) b.hi
    push_cast at h1
    rw [e, le_div_iff₀ htU]
    have h4 : ((a.lo * U / b.hi : ℕ) : ℝ) * (t * U) ≤ ((a.lo * U / b.hi : ℕ) : ℝ) * b.hi :=
      mul_le_mul_of_nonneg_left hbh (Nat.cast_nonneg _)
    have h5 : (a.lo : ℝ) * U ≤ r * U * U := mul_le_mul_of_nonneg_right hal hU.le
    linarith
  · simp only [divBy]
    have h1 := le_up_mul (a.hi * U) hb0
    push_cast at h1
    rw [e, div_le_iff₀ htU]
    have h4 : (up (a.hi * U) b.lo : ℝ) * b.lo ≤ (up (a.hi * U) b.lo : ℝ) * (t * U) :=
      mul_le_mul_of_nonneg_left hbl (Nat.cast_nonneg _)
    have h5 : r * U * U ≤ (a.hi : ℝ) * U := mul_le_mul_of_nonneg_right hah hU.le
    linarith

/-! ### The Taylor loop of `exp_reduced` -/

open Feelite.LogSeriesBoundsSpec (expTerm)
open Finset (range)

/-- One iteration `j` of the loop: `term = term * x / j`, `sum = sum + term`. -/
def step (x : NI) (j : ℕ) (s : NI × NI) : NI × NI :=
  let term := divWord (times s.1 x) j
  (term, plus s.2 term)

/-- The loop state `(term, sum)` after `n` iterations. -/
def run (x : NI) : ℕ → NI × NI
  | 0 => (⟨U, U⟩, ⟨U, U⟩)
  | n + 1 => step x (n + 1) (run x n)

/-- `exp_reduced` with `terms` loop iterations and its tail correction. -/
def expReduced (x : NI) (terms : ℕ) : NI :=
  let s := run x terms
  let next := divWord (times s.1 x) (terms + 1)
  ⟨s.2.lo, s.2.hi + 2 * next.hi⟩

theorem expTerm_nonneg {ξ : ℝ} (hξ : 0 ≤ ξ) (n : ℕ) : 0 ≤ expTerm ξ n :=
  div_nonneg (pow_nonneg hξ n) (Nat.cast_nonneg _)

theorem expTerm_succ (ξ : ℝ) (n : ℕ) :
    expTerm ξ (n + 1) = expTerm ξ n * ξ / ((n + 1 : ℕ) : ℝ) := by
  unfold expTerm
  have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem run_encl {x : NI} {ξ : ℝ} (hξ : 0 ≤ ξ) (hx : Encl x ξ) (n : ℕ) :
    Encl (run x n).1 (expTerm ξ n) ∧
      Encl (run x n).2 (∑ j ∈ range (n + 1), expTerm ξ j) := by
  induction n with
  | zero =>
    have h0 : expTerm ξ 0 = 1 := by simp [expTerm]
    have hp : Encl (⟨U, U⟩ : NI) 1 := encl_point U 1 (by simp)
    constructor
    · rw [h0]; exact hp
    · rw [zero_add, Finset.sum_range_one, h0]; exact hp
  | succ n ih =>
    obtain ⟨ht, hs⟩ := ih
    have hterm : Encl (divWord (times (run x n).1 x) (n + 1)) (expTerm ξ (n + 1)) := by
      rw [expTerm_succ]
      exact encl_divWord (Nat.succ_pos n) (encl_times (expTerm_nonneg hξ n) hξ ht hx)
    constructor
    · exact hterm
    · rw [Finset.sum_range_succ]
      exact encl_plus hs hterm

/-- The enclosure of `exp ξ`, given the series bound for the number of terms used. -/
theorem expReduced_encl {x : NI} {ξ : ℝ} (terms : ℕ) (hξ : 0 ≤ ξ) (hx : Encl x ξ)
    (series : (∑ j ∈ range (terms + 1), expTerm ξ j) ≤ Real.exp ξ ∧
      Real.exp ξ ≤ (∑ j ∈ range (terms + 1), expTerm ξ j) + 2 * expTerm ξ (terms + 1)) :
    Encl (expReduced x terms) (Real.exp ξ) := by
  obtain ⟨ht, hs⟩ := run_encl hξ hx terms
  have hnext : Encl (divWord (times (run x terms).1 x) (terms + 1)) (expTerm ξ (terms + 1)) := by
    rw [expTerm_succ]
    exact encl_divWord (Nat.succ_pos terms) (encl_times (expTerm_nonneg hξ terms) hξ ht hx)
  have hU := U_posR
  constructor
  · show (((run x terms).2.lo : ℕ) : ℝ) ≤ Real.exp ξ * U
    have := mul_le_mul_of_nonneg_right series.1 hU.le
    linarith [hs.1]
  · show Real.exp ξ * U ≤
      (((run x terms).2.hi + 2 * (divWord (times (run x terms).1 x) (terms + 1)).hi : ℕ) : ℝ)
    have := mul_le_mul_of_nonneg_right series.2 hU.le
    push_cast
    linarith [hs.2, hnext.2]

/-! ### Magnitude of the upper endpoints -/

/-- Rounding slack of the upper endpoint of term `n`, in grid units. -/
noncomputable def slack (n : ℕ) : ℝ :=
  if n = 0 then 0 else if n = 1 then 2 else if n = 2 then 5 else 8

theorem slack_step (n : ℕ) : 3 * slack n / ((n + 1 : ℕ) : ℝ) + 2 ≤ slack (n + 1) := by
  match n with
  | 0 => norm_num [slack]
  | 1 => norm_num [slack]
  | 2 => norm_num [slack]
  | k + 3 =>
    have h : (4 : ℝ) ≤ ((k + 3 + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    have e1 : slack (k + 3) = 8 := by simp [slack]
    have e2 : slack (k + 3 + 1) = 8 := by simp [slack]
    rw [e1, e2, div_add' _ _ _ (by positivity), div_le_iff₀ (by positivity)]
    linarith

theorem slack_le (n : ℕ) : slack n ≤ 8 := by
  unfold slack; split_ifs <;> norm_num

/-- `up (up (h * x) U) j` is at most `3 h / j + 2` when `x ≤ 3 U`. -/
theorem upper_step {h xhi j : ℕ} (hj : 0 < j) (hx : xhi ≤ 3 * U) :
    ((up (up (h * xhi) U) j : ℕ) : ℝ) * j ≤ 3 * h + 2 * j := by
  have hU := U_posR
  have h1 := up_mul_le (h * xhi) U
  have h2 := up_mul_le (up (h * xhi) U) j
  have hxR : (xhi : ℝ) ≤ 3 * U := by exact_mod_cast hx
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h3 : ((h * xhi : ℕ) : ℝ) ≤ 3 * h * U := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) h]
  have h4 : (up (h * xhi) U : ℝ) ≤ 3 * h + 1 := by
    have : (up (h * xhi) U : ℝ) * U ≤ (3 * h + 1) * U := by linarith
    exact le_of_mul_le_mul_right this hU
  linarith

theorem pow_three_div_factorial_le (n : ℕ) : (3 : ℝ) ^ n / n.factorial ≤ 9 / 2 := by
  have key : ∀ k : ℕ, (3 : ℝ) ^ (k + 2) / (k + 2).factorial ≤ 9 / 2 := by
    intro k
    induction k with
    | zero => norm_num [Nat.factorial]
    | succ k ih =>
      have e := expTerm_succ 3 (k + 2)
      unfold expTerm at e
      rw [show k + 1 + 2 = k + 2 + 1 from rfl, e]
      have hpos : (0 : ℝ) < ((k + 2 + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_iff₀ hpos]
      have hk : (3 : ℝ) ≤ ((k + 2 + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hnn : (0 : ℝ) ≤ (3 : ℝ) ^ (k + 2) / (k + 2).factorial := by positivity
      nlinarith
  match n with
  | 0 => norm_num
  | 1 => norm_num
  | k + 2 => exact key k

theorem term_hi_le {x : NI} (hx : x.hi ≤ 3 * U) (n : ℕ) :
    (((run x n).1.hi : ℕ) : ℝ) ≤ (3 : ℝ) ^ n / n.factorial * U + slack n := by
  induction n with
  | zero => simp [run, slack]
  | succ n ih =>
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hs := upper_step (h := (run x n).1.hi) (Nat.succ_pos n) hx
    have he := expTerm_succ 3 n
    unfold expTerm at he
    have hsl := slack_step n
    show ((up (up ((run x n).1.hi * x.hi) U) (n + 1) : ℕ) : ℝ) ≤ _
    rw [he]
    have h5 : ((up (up ((run x n).1.hi * x.hi) U) (n + 1) : ℕ) : ℝ) ≤
        (3 * ((run x n).1.hi : ℝ) + 2 * ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hpos]; exact hs
    have h6 : (3 * ((run x n).1.hi : ℝ) + 2 * ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) ≤
        3 * ((3 : ℝ) ^ n / n.factorial * U + slack n) / ((n + 1 : ℕ) : ℝ) + 2 := by
      rw [div_add' _ _ _ hpos.ne', div_le_div_iff_of_pos_right hpos]
      linarith
    have h7 : 3 * ((3 : ℝ) ^ n / n.factorial * U + slack n) / ((n + 1 : ℕ) : ℝ) + 2 =
        (3 : ℝ) ^ n / n.factorial * 3 / ((n + 1 : ℕ) : ℝ) * U +
          (3 * slack n / ((n + 1 : ℕ) : ℝ) + 2) := by
      field_simp
      ring
    linarith

theorem sixteen_le_U : (16 : ℝ) ≤ U := by
  have : (16 : ℕ) ≤ U := by unfold U; norm_num
  exact_mod_cast this

/-- Every term's upper endpoint is at most `5 U`. -/
theorem term_hi_le_five {x : NI} (hx : x.hi ≤ 3 * U) (n : ℕ) : (run x n).1.hi ≤ 5 * U := by
  have h1 := term_hi_le hx n
  have h2 := pow_three_div_factorial_le n
  have h3 := slack_le n
  have hU := U_posR
  have : (((run x n).1.hi : ℕ) : ℝ) ≤ 5 * U := by
    nlinarith [sixteen_le_U]
  exact_mod_cast this

theorem sum_hi_le {x : NI} (hx : x.hi ≤ 3 * U) (n : ℕ) : (run x n).2.hi ≤ (n + 1) * (5 * U) := by
  induction n with
  | zero => simp [run]; omega
  | succ n ih =>
    have h := term_hi_le_five hx (n + 1)
    show (run x n).2.hi + (run x (n + 1)).1.hi ≤ _
    nlinarith

end Feelite.TranscendentalIntervalKernelMath
