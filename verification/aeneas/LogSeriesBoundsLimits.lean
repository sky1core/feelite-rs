import LogSeriesBoundsArithmetic

namespace Feelite.LogSeriesBounds

theorem Bracket.mul_add {x y : ℝ} {l h p q : ℕ}
    (hx : Bracket x l h) (hy : Bracket y p q) (d : ℕ) :
    Bracket (d * x + y) (d * l + p) (d * h + q) := by
  unfold Bracket at *
  rw [add_mul, mul_assoc]
  push_cast
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg d)) hy.1,
    add_le_add (mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg d)) hy.2⟩

theorem Bracket.inside {x : ℝ} {l h : ℕ}
    (hx : Bracket x l h) (g u v : ℕ)
    (lo : u * scale < l * g) (hi : h * g < v * scale) :
    (u : ℝ) < x * g ∧ x * g < (v : ℝ) := by
  have hg : 0 ≤ (g : ℝ) := Nat.cast_nonneg _
  have hs : 0 ≤ (scale : ℝ) := Nat.cast_nonneg _
  have low : (u : ℝ) * scale < l * (g : ℝ) := by exact_mod_cast lo
  have high : (h : ℝ) * g < v * (scale : ℝ) := by exact_mod_cast hi
  have left := low.trans_le (mul_le_mul_of_nonneg_right hx.1 hg)
  have right := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hx.2 hg) high
  rw [mul_right_comm x] at left right
  exact ⟨lt_of_mul_lt_mul_right left hs, lt_of_mul_lt_mul_right right hs⟩

def twoLower := lower 1 3 118
def twoUpper := upper 1 3 118
def tenLower := 3 * twoLower + lower 1 9 59
def tenUpper := 3 * twoUpper + upper 1 9 59

theorem two_bracket : Bracket (Real.log 2) twoLower twoUpper := by
  have h := log_bracket 1 3 118 (by decide) (by decide) (by decide +kernel)
  rw [show ((1 + (↑(1 : ℕ) : ℝ) / (↑(3 : ℕ) : ℝ)) /
    (1 - (↑(1 : ℕ) : ℝ) / (↑(3 : ℕ) : ℝ))) = 2 by norm_num] at h
  exact h

theorem ten_bracket : Bracket (Real.log 10) tenLower tenUpper := by
  have h := log_bracket 1 9 59 (by decide) (by decide) (by decide +kernel)
  have eq : Real.log 10 = (↑(3 : ℕ) : ℝ) * Real.log 2 +
      Real.log ((1 + (↑(1 : ℕ) : ℝ) / (↑(9 : ℕ) : ℝ)) /
        (1 - (↑(1 : ℕ) : ℝ) / (↑(9 : ℕ) : ℝ))) := by
    rw [← Real.log_pow, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [eq]
  exact two_bracket.mul_add h 3

end Feelite.LogSeriesBounds
