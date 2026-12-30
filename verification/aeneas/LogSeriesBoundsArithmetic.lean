import LogSeriesBoundsSpec

namespace Feelite.LogSeriesBounds

open Finset (range)

def scale : ℕ := 10 ^ 110

private def term (a b j : ℕ) : ℕ :=
  scale * a ^ (2 * j + 1) / (b ^ (2 * j + 1) * (2 * j + 1))

private def total (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => total a b n + term a b n

def lower (a b n : ℕ) : ℕ := 2 * total a b n

def upper (a b n : ℕ) : ℕ := 2 * (total a b n + n + 1)

def Bracket (x : ℝ) (lo hi : ℕ) : Prop :=
  (lo : ℝ) ≤ x * scale ∧ x * scale ≤ (hi : ℝ)

private theorem quotient (p q : ℕ) (pos : 0 < q) :
    ((p / q : ℕ) : ℝ) ≤ (p : ℝ) / q ∧ (p : ℝ) / q ≤ ((p / q : ℕ) : ℝ) + 1 := by
  have h : 0 < (q : ℝ) := by exact_mod_cast pos
  rw [le_div_iff₀ h, div_le_iff₀ h]
  constructor
  · exact_mod_cast Nat.div_mul_le_self p q
  · rw [mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ p pos).le

private theorem term_bracket (a b j : ℕ) (pos : 0 < b) :
    Bracket (((a : ℝ) / b) ^ (2 * j + 1) / (2 * (j : ℝ) + 1))
      (term a b j) (term a b j + 1) := by
  have h := quotient (scale * a ^ (2 * j + 1)) (b ^ (2 * j + 1) * (2 * j + 1))
    (by positivity)
  have eq : ((a : ℝ) / b) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) * scale =
      ((scale * a ^ (2 * j + 1) : ℕ) : ℝ) /
        ((b ^ (2 * j + 1) * (2 * j + 1) : ℕ) : ℝ) := by
    push_cast
    rw [div_pow, div_div, mul_comm _ (scale : ℝ), ← mul_div_assoc]
  unfold Bracket term
  rw [eq, Nat.cast_add, Nat.cast_one]
  exact h

private theorem sum_bracket (a b n : ℕ) (pos : 0 < b) :
    Bracket (∑ j ∈ range n, ((a : ℝ) / b) ^ (2 * j + 1) / (2 * (j : ℝ) + 1))
      (total a b n) (total a b n + n) := by
  induction n with
  | zero => simp [Bracket, total]
  | succ n ih =>
    have h := term_bracket a b n pos
    unfold Bracket at *
    rw [Finset.sum_range_succ, total, add_mul]
    push_cast at ih h ⊢
    exact ⟨add_le_add ih.1 h.1, by linarith only [ih.2, h.2]⟩

private theorem tail_bound (z : ℝ) (nonneg : 0 ≤ z) (small : z ≤ 1 / 2) (d : ℕ)
    (bound : 2 * (scale : ℝ) * z ^ d ≤ 1) :
    z ^ d / (1 - z ^ 2) * scale ≤ 1 := by
  have h : (1 : ℝ) / 2 ≤ 1 - z ^ 2 := by
    have := pow_le_pow_left₀ nonneg small 2
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [h] : 0 < 1 - z ^ 2)]
  linarith only [bound, h]

theorem log_bracket (a b n : ℕ) (pos : 0 < b) (small : 2 * a ≤ b)
    (tail : 2 * scale * a ^ (2 * n + 1) ≤ b ^ (2 * n + 1)) :
    Bracket (Real.log ((1 + (a : ℝ) / b) / (1 - (a : ℝ) / b)))
      (lower a b n) (upper a b n) := by
  have hb : 0 < (b : ℝ) := by exact_mod_cast pos
  have hz : 0 ≤ (a : ℝ) / b := by positivity
  have hs : (a : ℝ) / b ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hb (by norm_num : (0 : ℝ) < 2), one_mul, mul_comm]
    exact_mod_cast small
  have ht := tail_bound _ hz hs (2 * n + 1) (by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast tail)
  have h1 : (a : ℝ) / b < 1 := by linarith only [hs]
  have hp : 0 ≤ (scale : ℝ) := Nat.cast_nonneg _
  have hl := mul_le_mul_of_nonneg_right (Real.sum_range_le_log_div hz h1 n) hp
  have hu := mul_le_mul_of_nonneg_right (Real.log_div_le_sum_range_add hz h1 n) hp
  have h := sum_bracket a b n pos
  rw [add_mul] at hu
  unfold Bracket at h ⊢
  unfold lower upper
  push_cast at h ⊢
  constructor
  · linarith only [hl, h.1]
  · linarith only [hu, h.2, ht]

end Feelite.LogSeriesBounds
