import TranscendentalIntervalKernelSpec

/-!
Rounding facts: every tick in the candidate range is within two ticks of the enclosed
value, the preferred tick lies in the candidate range, and the overflow branch is taken
only when the half-even rounding of the true value reaches the limit.
-/

namespace Feelite.TranscendentalIntervalKernelTicks

open Feelite.TranscendentalIntervalKernelMath (up floor_mul_le le_up_mul)
open Feelite.TranscendentalIntervalKernelSpec (halfEven)

theorem up_le_of_le_mul {a t m : ℕ} (h : a ≤ m * t) : up a t ≤ m := by
  unfold up
  split_ifs with hz
  · have : a / t ≤ m := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact h)
    omega
  · have hne : a ≠ m * t := by
      intro e; apply hz; rw [e]; exact Nat.mul_mod_left m t
    have hlt : a < t * m := by rw [Nat.mul_comm]; exact lt_of_le_of_ne h hne
    have : a / t < m := Nat.div_lt_of_lt_mul hlt
    omega

theorem le_halfEven (n t : ℕ) : n / t ≤ halfEven n t := by
  unfold halfEven AggregateDecimalDownshiftSpec.rounded; split_ifs <;> omega

theorem halfEven_le_succ (n t : ℕ) : halfEven n t ≤ n / t + 1 := by
  unfold halfEven AggregateDecimalDownshiftSpec.rounded; split_ifs <;> omega

theorem two_halfEven_mul_le (n t : ℕ) : 2 * halfEven n t * t ≤ 2 * n + t := by
  have hdm := Nat.div_add_mod n t
  unfold halfEven AggregateDecimalDownshiftSpec.rounded
  split_ifs with h
  · unfold AggregateDecimalDownshiftSpec.up at h
    simp only [decide_eq_true_eq] at h
    have ht : t ≤ 2 * (n % t) := by rcases h with h | h <;> omega
    nlinarith
  · have hm := Nat.mul_div_le n t
    have e : 2 * (n / t) * t = 2 * (t * (n / t)) := by ring
    rw [e]; omega

theorem candidate_within {lo hi t k : ℕ} {τ : ℝ} (ht : 0 < t)
    (hlo : (lo : ℝ) ≤ τ * t) (hhi : τ * t ≤ hi)
    (h1 : up hi t - 2 ≤ k) (h2 : k ≤ lo / t + 2) : |(k : ℝ) - τ| ≤ 2 := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have a := floor_mul_le lo t
  have b := le_up_mul hi ht
  have hfl : ((lo / t : ℕ) : ℝ) ≤ τ := le_of_mul_le_mul_right (by linarith) htR
  have hup : τ ≤ (up hi t : ℝ) := le_of_mul_le_mul_right (by linarith) htR
  have h1' : (up hi t : ℝ) ≤ k + 2 := by exact_mod_cast (Nat.sub_le_iff_le_add.mp h1)
  have h2' : (k : ℝ) ≤ ((lo / t : ℕ) : ℝ) + 2 := by exact_mod_cast h2
  rw [abs_le]; constructor <;> linarith

theorem low_le_preferred {lo hi t : ℕ} (ht : 0 < t) (hw : hi ≤ lo + t) :
    up hi t - 2 ≤ halfEven lo t := by
  have h : up hi t ≤ lo / t + 2 := by
    apply up_le_of_le_mul
    have := Nat.lt_mul_div_succ lo ht
    nlinarith
  have := le_halfEven lo t
  omega

theorem overflow_justified {lo t L : ℕ} {τ : ℝ} (ht : 0 < t) (hlo : (lo : ℝ) ≤ τ * t)
    (h : L ≤ halfEven lo t) : (L : ℝ) - 1 / 2 ≤ τ := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have h2 : (2 * (halfEven lo t : ℝ) * t) ≤ 2 * lo + t := by
    exact_mod_cast two_halfEven_mul_le lo t
  have hL : (L : ℝ) ≤ halfEven lo t := by exact_mod_cast h
  have : ((L : ℝ) - 1 / 2) * t ≤ τ * t := by nlinarith
  exact le_of_mul_le_mul_right this htR

end Feelite.TranscendentalIntervalKernelTicks
