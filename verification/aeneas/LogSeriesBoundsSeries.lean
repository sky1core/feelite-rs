import LogSeriesBoundsSpec
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace Feelite.LogSeriesBounds

open LogSeriesBoundsSpec
open feelite_decnum.fixed_exp_log (LOG_TERMS EXP_TERMS)
open Finset (range)
open Filter
open scoped Topology

theorem log_series : LogSeries := by
  intro z hz hzhalf
  let n := LOG_TERMS.val
  change logPartial z n ≤ Real.log ((1 + z) / (1 - z)) ∧
    Real.log ((1 + z) / (1 - z)) ≤ logPartial z n + 4 * z ^ (2 * n + 1)
  have hzlt : z < 1 := by linarith only [hzhalf]
  have hlower := Real.sum_range_le_log_div hz hzlt n
  have hupper := Real.log_div_le_sum_range_add hz hzlt n
  have hsq := pow_le_pow_left₀ hz hzhalf 2
  norm_num at hsq
  have hden : (1 : ℝ) / 2 ≤ 1 - z ^ 2 := by linarith only [hsq]
  have htail : z ^ (2 * n + 1) / (1 - z ^ 2) ≤ z ^ (2 * n + 1) / (1 / 2) :=
    div_le_div_of_nonneg_left (pow_nonneg hz _) (by norm_num) hden
  unfold logPartial
  exact ⟨by linarith only [hlower], by linarith only [hupper, htail]⟩

private theorem expTerm_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ expTerm x k :=
  div_nonneg (pow_nonneg hx _) (Nat.cast_nonneg _)

private theorem expTerm_succ_le_half {x : ℝ} (hx : 0 ≤ x) (hx3 : x ≤ 3)
    {k : ℕ} (hk : 5 ≤ k) : expTerm x (k + 1) ≤ expTerm x k / 2 := by
  have hk' : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hfactor : x ≤ ((k : ℝ) + 1) / 2 := by linarith only [hx3, hk']
  have hpos : 0 < (k : ℝ) + 1 := by positivity
  calc
    expTerm x (k + 1) = expTerm x k * x / ((k : ℝ) + 1) := by
      simp only [expTerm, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      rw [div_mul_eq_mul_div₀, div_div, mul_comm ((k : ℝ) + 1)]
    _ ≤ expTerm x k / 2 := by
      apply (div_le_iff₀ hpos).2
      calc
        expTerm x k * x ≤ expTerm x k * (((k : ℝ) + 1) / 2) :=
          mul_le_mul_of_nonneg_left hfactor (expTerm_nonneg hx k)
        _ = expTerm x k / 2 * ((k : ℝ) + 1) := by ring

private theorem exp_partial_bounds {x : ℝ} (hx : 0 ≤ x) (hx3 : x ≤ 3)
    {n : ℕ} (hn : 5 ≤ n) :
    (∑ j ∈ range n, expTerm x j) ≤ Real.exp x ∧
      Real.exp x ≤ (∑ j ∈ range n, expTerm x j) + 2 * expTerm x n := by
  let p (k : ℕ) := ∑ j ∈ range k, expTerm x j
  change p n ≤ Real.exp x ∧ Real.exp x ≤ p n + 2 * expTerm x n
  have hp_succ (k : ℕ) : p (k + 1) = p k + expTerm x k := Finset.sum_range_succ _ _
  have hp : Monotone p := monotone_nat_of_le_succ fun k => by
    rw [hp_succ]
    exact le_add_of_nonneg_right (expTerm_nonneg hx k)
  let upper (k : ℕ) := p (n + k) + 2 * expTerm x (n + k)
  have hupper : Antitone upper := antitone_nat_of_succ_le fun k => by
    have hhalf := expTerm_succ_le_half hx hx3 (k := n + k) (by omega)
    change p (n + k + 1) + 2 * expTerm x (n + k + 1) ≤ p (n + k) + 2 * expTerm x (n + k)
    rw [hp_succ]
    linarith only [hhalf]
  have hlim : Tendsto p atTop (𝓝 (Real.exp x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat
  constructor
  · exact ge_of_tendsto hlim (eventually_atTop.2 ⟨n, fun k hk => hp hk⟩)
  · refine le_of_tendsto hlim (eventually_atTop.2 ⟨n, fun k hk => ?_⟩)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    calc
      p (n + j) ≤ upper j := le_add_of_nonneg_right (by positivity [expTerm_nonneg hx (n + j)])
      _ ≤ upper 0 := hupper (Nat.zero_le j)
      _ = p n + 2 * expTerm x n := rfl

theorem exp_series : ExpSeries := by
  intro x hx hx3
  apply exp_partial_bounds hx hx3
  unfold EXP_TERMS
  decide +kernel

#print axioms log_series
#print axioms exp_series

end Feelite.LogSeriesBounds
