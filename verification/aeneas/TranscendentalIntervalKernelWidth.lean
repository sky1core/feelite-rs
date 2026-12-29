import TranscendentalIntervalKernelMath

/-!
Width of the intervals produced by the Taylor loop of `exp_reduced` and by the reciprocal,
in grid units.
-/

namespace Feelite.TranscendentalIntervalKernelWidth

open Feelite.TranscendentalIntervalKernelMath

theorem floor_floor_le_up_up {a b : ℕ} (h : a ≤ b) (d j : ℕ) :
    a / d / j ≤ up (up b d) j :=
  calc a / d / j ≤ up b d / j :=
        Nat.div_le_div_right ((Nat.div_le_div_right h).trans (floor_le_up b d))
    _ ≤ up (up b d) j := floor_le_up _ _

theorem run_ordered {x : NI} (hx : x.lo ≤ x.hi) (n : ℕ) :
    (run x n).1.lo ≤ (run x n).1.hi ∧ (run x n).2.lo ≤ (run x n).2.hi := by
  induction n with
  | zero => exact ⟨le_refl _, le_refl _⟩
  | succ n ih =>
    have ht : (run x (n + 1)).1.lo ≤ (run x (n + 1)).1.hi :=
      floor_floor_le_up_up (Nat.mul_le_mul ih.1 hx) U (n + 1)
    exact ⟨ht, Nat.add_le_add ih.2 ht⟩

theorem sum_lo_ge (x : NI) (n : ℕ) : U ≤ (run x n).2.lo := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => exact ih.trans (Nat.le_add_right _ _)

/-- One step of the term recurrence widens by at most `(3 w + 5 W + 2) / j + 2`. -/
theorem step_width {tlo thi xlo xhi j : ℕ} (hj : 0 < j) (ht : tlo ≤ thi) (ht5 : thi ≤ 5 * U)
    (hx : xlo ≤ xhi) (hx3 : xhi ≤ 3 * U) :
    (((up (up (thi * xhi) U) j : ℕ) : ℝ) - ((tlo * xlo / U / j : ℕ) : ℝ)) * j ≤
      3 * ((thi : ℝ) - tlo) + 5 * ((xhi : ℝ) - xlo) + 2 + 2 * j := by
  have hU := U_posR
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have h1 := up_mul_le (up (thi * xhi) U) j
  have h2 := up_mul_le (thi * xhi) U
  have h3 := lt_floor_succ_mul (tlo * xlo / U) hj
  have h4 := lt_floor_succ_mul (tlo * xlo) U_pos
  have htR : (tlo : ℝ) ≤ thi := by exact_mod_cast ht
  have ht5R : (thi : ℝ) ≤ 5 * U := by exact_mod_cast ht5
  have hxR : (xlo : ℝ) ≤ xhi := by exact_mod_cast hx
  have hx3R : (xhi : ℝ) ≤ 3 * U := by exact_mod_cast hx3
  have hxlo : (0 : ℝ) ≤ xlo := Nat.cast_nonneg _
  push_cast at h2 h4
  have key : (thi : ℝ) * xhi - tlo * xlo ≤ (5 * ((xhi : ℝ) - xlo) + 3 * ((thi : ℝ) - tlo)) * U := by
    have e : (thi : ℝ) * xhi - tlo * xlo = thi * (xhi - xlo) + xlo * (thi - tlo) := by ring
    rw [e]
    have a1 : (thi : ℝ) * (xhi - xlo) ≤ 5 * U * (xhi - xlo) :=
      mul_le_mul_of_nonneg_right ht5R (by linarith)
    have a2 : (xlo : ℝ) * (thi - tlo) ≤ 3 * U * (thi - tlo) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have h5 : ((up (thi * xhi) U : ℕ) : ℝ) - ((tlo * xlo / U : ℕ) : ℝ) ≤
      5 * ((xhi : ℝ) - xlo) + 3 * ((thi : ℝ) - tlo) + 2 := by
    have : (((up (thi * xhi) U : ℕ) : ℝ) - ((tlo * xlo / U : ℕ) : ℝ)) * U ≤
        (5 * ((xhi : ℝ) - xlo) + 3 * ((thi : ℝ) - tlo) + 2) * U := by linarith
    exact le_of_mul_le_mul_right this hU
  linarith

/-- Bound of the width of term `n`, for an argument of width `W`. -/
noncomputable def termWidth (W : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else if n = 1 then 5 * W + 4 else if n = 2 then 10 * W + 9 else 12 * W + 12

theorem termWidth_step {W : ℝ} (hW : 0 ≤ W) (n : ℕ) :
    (3 * termWidth W n + 5 * W + 2) / ((n + 1 : ℕ) : ℝ) + 2 ≤ termWidth W (n + 1) := by
  match n with
  | 0 =>
    have e1 : termWidth W 0 = 0 := by simp [termWidth]
    have e2 : termWidth W (0 + 1) = 5 * W + 4 := by simp [termWidth]
    rw [e1, e2]; norm_num; linarith
  | 1 =>
    have e1 : termWidth W 1 = 5 * W + 4 := by simp [termWidth]
    have e2 : termWidth W (1 + 1) = 10 * W + 9 := by simp [termWidth]
    rw [e1, e2]; norm_num; linarith
  | 2 =>
    have e1 : termWidth W 2 = 10 * W + 9 := by simp [termWidth]
    have e2 : termWidth W (2 + 1) = 12 * W + 12 := by simp [termWidth]
    rw [e1, e2]; norm_num; linarith
  | k + 3 =>
    have h : (4 : ℝ) ≤ ((k + 3 + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    have e1 : termWidth W (k + 3) = 12 * W + 12 := by simp [termWidth]
    have e2 : termWidth W (k + 3 + 1) = 12 * W + 12 := by simp [termWidth]
    rw [e1, e2, div_add' _ _ _ (by positivity), div_le_iff₀ (by positivity)]
    nlinarith

theorem termWidth_le {W : ℝ} (hW : 0 ≤ W) (n : ℕ) : termWidth W n ≤ 12 * W + 12 := by
  unfold termWidth; split_ifs <;> linarith

theorem term_width {x : NI} (hx : x.lo ≤ x.hi) (hx3 : x.hi ≤ 3 * U) (n : ℕ) :
    (((run x n).1.hi : ℕ) : ℝ) - ((run x n).1.lo : ℕ) ≤
      termWidth ((x.hi : ℝ) - x.lo) n := by
  have hW : (0 : ℝ) ≤ (x.hi : ℝ) - x.lo := by
    have : (x.lo : ℝ) ≤ x.hi := by exact_mod_cast hx
    linarith
  induction n with
  | zero => simp [run, termWidth]
  | succ n ih =>
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hs := step_width (Nat.succ_pos n) (run_ordered hx n).1 (term_hi_le_five hx3 n) hx hx3
    have hstep := termWidth_step hW n
    have h5 : (((run x (n + 1)).1.hi : ℕ) : ℝ) - ((run x (n + 1)).1.lo : ℕ) ≤
        (3 * ((((run x n).1.hi : ℕ) : ℝ) - ((run x n).1.lo : ℕ)) + 5 * ((x.hi : ℝ) - x.lo) + 2 +
          2 * ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hpos]; exact hs
    have h6 : (3 * ((((run x n).1.hi : ℕ) : ℝ) - ((run x n).1.lo : ℕ)) + 5 * ((x.hi : ℝ) - x.lo) + 2 +
          2 * ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) ≤
        (3 * termWidth ((x.hi : ℝ) - x.lo) n + 5 * ((x.hi : ℝ) - x.lo) + 2) / ((n + 1 : ℕ) : ℝ) + 2 := by
      rw [div_add' _ _ _ hpos.ne', div_le_div_iff_of_pos_right hpos]
      linarith
    linarith

theorem sum_width {x : NI} (hx : x.lo ≤ x.hi) (hx3 : x.hi ≤ 3 * U) (n : ℕ) :
    (((run x n).2.hi : ℕ) : ℝ) - ((run x n).2.lo : ℕ) ≤
      n * (12 * ((x.hi : ℝ) - x.lo) + 12) := by
  have hW : (0 : ℝ) ≤ (x.hi : ℝ) - x.lo := by
    have : (x.lo : ℝ) ≤ x.hi := by exact_mod_cast hx
    linarith
  induction n with
  | zero => simp [run]
  | succ n ih =>
    have ht := (term_width hx hx3 (n + 1)).trans (termWidth_le hW (n + 1))
    have e : (run x (n + 1)).2 = plus (run x n).2 (run x (n + 1)).1 := rfl
    rw [e]
    simp only [plus]
    push_cast
    linarith

theorem tail_small : 3 ^ 129 * U ≤ Nat.factorial 129 := by
  unfold U
  decide +kernel

/-- The upper endpoint of term 129 is at most nine grid units. -/
theorem tail_hi_le {x : NI} (hx3 : x.hi ≤ 3 * U) : (run x 129).1.hi ≤ 9 := by
  have h := term_hi_le hx3 129
  have hs : slack 129 = 8 := by simp [slack]
  have hf : (0 : ℝ) < (Nat.factorial 129 : ℝ) := by positivity
  have ht : (3 : ℝ) ^ 129 / (Nat.factorial 129 : ℝ) * U ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hf]
    exact_mod_cast tail_small
  have : (((run x 129).1.hi : ℕ) : ℝ) ≤ 9 := by linarith
  exact_mod_cast this

/-- The endpoints of `expReduced` in terms of the loop state. Stated for a variable term
count so that checking them does not evaluate the loop. -/
theorem expReduced_lo (x : NI) (n : ℕ) : (expReduced x n).lo = (run x n).2.lo := rfl

theorem expReduced_hi (x : NI) (n m : ℕ) (hm : m = n + 1) :
    (expReduced x n).hi = (run x n).2.hi + 2 * (run x m).1.hi := by
  subst hm
  rfl

theorem expReduced_width {x : NI} (hx : x.lo ≤ x.hi) (hx3 : x.hi ≤ 3 * U) :
    (((expReduced x 128).hi : ℕ) : ℝ) - ((expReduced x 128).lo : ℕ) ≤
      128 * (12 * ((x.hi : ℝ) - x.lo) + 12) + 18 := by
  have hs := sum_width hx hx3 128
  have ht : (((run x 129).1.hi : ℕ) : ℝ) ≤ 9 := by exact_mod_cast tail_hi_le hx3
  rw [expReduced_hi x 128 129 rfl, expReduced_lo]
  push_cast at hs ⊢
  linarith

theorem expReduced_lo_ge (x : NI) : U ≤ (expReduced x 128).lo := by
  rw [expReduced_lo]
  exact sum_lo_ge x 128

theorem expReduced_ordered {x : NI} (hx : x.lo ≤ x.hi) :
    (expReduced x 128).lo ≤ (expReduced x 128).hi := by
  rw [expReduced_lo, expReduced_hi x 128 129 rfl]
  exact ((run_ordered hx 128).2).trans (Nat.le_add_right _ _)

theorem expReduced_hi_le {x : NI} (hx3 : x.hi ≤ 3 * U) :
    (expReduced x 128).hi ≤ 129 * (5 * U) + 18 := by
  have h1 := sum_hi_le hx3 128
  have h2 := tail_hi_le hx3
  have e := expReduced_hi x 128 129 rfl
  omega

/-- The reciprocal of an interval at or above one is at most two units wider. -/
theorem reciprocal_width {m : NI} (hlo : U ≤ m.lo) (hm : m.lo ≤ m.hi) :
    (((divBy ⟨U, U⟩ m).hi : ℕ) : ℝ) - ((divBy ⟨U, U⟩ m).lo : ℕ) ≤ ((m.hi : ℝ) - m.lo) + 2 := by
  have hU := U_posR
  have hloR : (U : ℝ) ≤ m.lo := by exact_mod_cast hlo
  have hmR : (m.lo : ℝ) ≤ m.hi := by exact_mod_cast hm
  have hlopos : (0 : ℝ) < m.lo := by linarith
  have hhipos : (0 : ℝ) < m.hi := by linarith
  have h1 := up_mul_le (U * U) m.lo
  have h2 := lt_floor_succ_mul (U * U) (Nat.lt_of_lt_of_le U_pos (hlo.trans hm))
  push_cast at h1 h2
  show ((up (U * U) m.lo : ℕ) : ℝ) - ((U * U / m.hi : ℕ) : ℝ) ≤ _
  set hiR := ((up (U * U) m.lo : ℕ) : ℝ)
  set loR := ((U * U / m.hi : ℕ) : ℝ)
  set a := (U : ℝ) * U / m.hi with ha
  have ha1 : a * m.hi = U * U := by rw [ha]; field_simp
  have ha2 : a ≤ m.lo := by
    rw [ha, div_le_iff₀ hhipos]
    nlinarith
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have ha3 : a < loR + 1 := by
    rw [ha, div_lt_iff₀ hhipos]; linarith
  have h4 : hiR - 1 ≤ a + ((m.hi : ℝ) - m.lo) := by
    have : (hiR - 1) * m.lo ≤ (a + ((m.hi : ℝ) - m.lo)) * m.lo := by
      nlinarith
    exact le_of_mul_le_mul_right this hlopos
  linarith

end Feelite.TranscendentalIntervalKernelWidth
