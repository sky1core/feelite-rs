import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
`Real.exp q` is irrational for every nonzero rational `q`, and `Real.log q` is irrational
for every positive rational `q` other than one. Hence the true value of `exp` at a nonzero
decimal and of `log` at a positive decimal other than one is never a finite decimal.
-/

namespace Feelite.ExpLogRationalIrrationality

open Polynomial
open scoped Nat

/-- Clearing denominators in the value of an integer polynomial at `a / b`. -/
private theorem scaled_eval (g : ℤ[X]) (a b : ℤ) (hb : b ≠ 0) (d : ℕ) (hd : g.natDegree ≤ d) :
    ∃ G : ℤ, (b : ℂ) ^ d * aeval ((a : ℂ) / b) g = G := by
  refine ⟨∑ i ∈ Finset.range (d + 1), g.coeff i * a ^ i * b ^ (d - i), ?_⟩
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hbc : (b : ℂ) ^ i ≠ 0 := pow_ne_zero _ (Int.cast_ne_zero.mpr hb)
  have hsplit : (b : ℂ) ^ d = (b : ℂ) ^ (d - i) * (b : ℂ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hid]
  rw [hsplit, zsmul_eq_mul, div_pow]
  field_simp

/-- The bound of the analytic lemma at a large prime is below one. -/
private theorem small (v b c : ℝ) (hv : 0 ≤ v) :
    ∃ N : ℕ, ∀ m ≥ N, v * |b| ^ m * (c ^ (m + 1) / (m ! : ℝ)) < 1 := by
  have lim := FloorSemiring.tendsto_pow_div_factorial_atTop (|b| * |c|)
  have pos : (0 : ℝ) < 1 / (v * |c| + 1) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 lim).2 _ pos)
  refine ⟨N, fun m hm => ?_⟩
  have fact : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have step : c ^ (m + 1) ≤ |c| * |c| ^ m := by
    rw [← pow_succ', ← abs_pow]
    exact le_abs_self _
  have bound : v * |b| ^ m * (c ^ (m + 1) / (m ! : ℝ)) ≤
      v * |c| * ((|b| * |c|) ^ m / (m ! : ℝ)) := by
    have h1 : c ^ (m + 1) / (m ! : ℝ) ≤ |c| * |c| ^ m / (m ! : ℝ) :=
      div_le_div_of_nonneg_right step fact.le
    calc v * |b| ^ m * (c ^ (m + 1) / (m ! : ℝ))
        ≤ v * |b| ^ m * (|c| * |c| ^ m / (m ! : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = v * |c| * ((|b| * |c|) ^ m / (m ! : ℝ)) := by rw [mul_pow]; ring
  have scaled : v * |c| * ((|b| * |c|) ^ m / (m ! : ℝ)) ≤ v * |c| * (1 / (v * |c| + 1)) :=
    mul_le_mul_of_nonneg_left (hN m hm).le (by positivity)
  have last : v * |c| * (1 / (v * |c| + 1)) < 1 := by
    have nonneg : 0 ≤ v * |c| := by positivity
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  exact (bound.trans scaled).trans_lt last

theorem irrational_exp_rat (q : ℚ) (hq : q ≠ 0) : Irrational (Real.exp q) := by
  rintro ⟨w, hw⟩
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = q.num := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = (q.den : ℤ) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = w.num := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℤ, v = (w.den : ℤ) := ⟨_, rfl⟩
  have a0 : a ≠ 0 := by rw [ha]; exact Rat.num_ne_zero.mpr hq
  have b0 : b ≠ 0 := by rw [hb]; exact Int.natCast_ne_zero.mpr q.den_nz
  have bpos : 0 < b := by rw [hb]; exact Int.natCast_pos.mpr q.den_pos
  have vpos : 0 < v := by rw [hv]; exact Int.natCast_pos.mpr w.den_pos
  have w0 : w ≠ 0 := by
    rintro rfl
    rw [Rat.cast_zero] at hw
    exact (Real.exp_pos _).ne hw
  have u0 : u ≠ 0 := by rw [hu]; exact Rat.num_ne_zero.mpr w0
  have qc : (q : ℂ) = (a : ℂ) / (b : ℂ) := by
    rw [ha, hb, Int.cast_natCast]
    exact Rat.cast_def q
  have expc : Complex.exp (q : ℂ) = (w : ℂ) := by
    rw [← Complex.ofReal_ratCast q, ← Complex.ofReal_exp, ← hw, Complex.ofReal_ratCast]
  have vw : (v : ℂ) * Complex.exp (q : ℂ) = (u : ℂ) := by
    rw [expc, hv, hu, Int.cast_natCast]
    exact_mod_cast Rat.den_mul_eq_num w
  obtain ⟨f, hf⟩ : ∃ f : ℤ[X], f = C b * X - C a := ⟨_, rfl⟩
  have f0 : f.eval 0 = -a := by rw [hf]; simp
  have fe : f.eval 0 ≠ 0 := by rw [f0]; exact neg_ne_zero.mpr a0
  have degree : f.natDegree ≤ 1 := by
    rw [hf]
    exact (natDegree_sub_le _ _).trans
      (max_le ((natDegree_C_mul_le b X).trans natDegree_X_le) (by simp))
  have root : (q : ℂ) ∈ f.aroots ℂ := by
    rw [mem_aroots]
    refine ⟨fun h => fe (by rw [h, eval_zero]), ?_⟩
    have bc : (b : ℂ) ≠ 0 := Int.cast_ne_zero.mpr b0
    rw [hf, qc]
    simp only [map_sub, map_mul, aeval_X, eq_intCast, map_intCast]
    rw [mul_div_assoc', mul_div_cancel_left₀ _ bc, sub_self]
  obtain ⟨c, approx⟩ := LindemannWeierstrass.exp_polynomial_approx f fe
  obtain ⟨N, hN⟩ := small (v : ℝ) (b : ℝ) c (by exact_mod_cast vpos.le)
  obtain ⟨p, large, prime⟩ := Nat.exists_infinite_primes
    (N + 1 + a.natAbs + 1 + u.natAbs + 1 + b.natAbs + 1)
  obtain ⟨n, ndvd, g, gdeg, near⟩ := approx p (by rw [f0, Int.natAbs_neg]; omega) prime
  have gdeg' : g.natDegree ≤ p - 1 :=
    gdeg.trans (Nat.sub_le_sub_right (by simpa using Nat.mul_le_mul_left p degree) 1)
  obtain ⟨G, hG⟩ := scaled_eval g a b b0 (p - 1) gdeg'
  rw [← qc] at hG
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z = n * u * b ^ (p - 1) - (p : ℤ) * v * G := ⟨_, rfl⟩
  have key : (z : ℂ) = (v : ℂ) * (b : ℂ) ^ (p - 1) *
      (n • Complex.exp (q : ℂ) - p • aeval (q : ℂ) g) := by
    rw [hz, zsmul_eq_mul, nsmul_eq_mul]
    push_cast
    linear_combination (-(n : ℂ) * (b : ℂ) ^ (p - 1)) * vw + ((p : ℂ) * (v : ℂ)) * hG
  have index : p - 1 + 1 = p := Nat.sub_add_cancel prime.one_le
  have below : |(z : ℝ)| < 1 := by
    have norm : ‖(z : ℂ)‖ ≤ (v : ℝ) * |(b : ℝ)| ^ (p - 1) *
        (c ^ p / ((p - 1)! : ℝ)) := by
      rw [key, norm_mul, norm_mul, norm_pow, Complex.norm_intCast, Complex.norm_intCast,
        abs_of_pos (by exact_mod_cast vpos : (0 : ℝ) < (v : ℝ))]
      exact mul_le_mul_of_nonneg_left (near root) (by positivity)
    rw [Complex.norm_intCast] at norm
    have tail := hN (p - 1) (by omega)
    rw [index] at tail
    exact norm.trans_lt tail
  have zero : z = 0 := by
    have : |z| < 1 := by exact_mod_cast below
    exact Int.abs_lt_one_iff.mp this
  have pz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp prime
  have divides : (p : ℤ) ∣ n * u * b ^ (p - 1) := by
    refine ⟨v * G, ?_⟩
    have := hz.symm.trans zero
    linarith
  have notDvd : ∀ t : ℤ, t ≠ 0 → t.natAbs < p → ¬ (p : ℤ) ∣ t := by
    intro t t0 small dvd
    have le := Nat.le_of_dvd (Int.natAbs_pos.mpr t0) (Int.natCast_dvd.mp dvd)
    omega
  rcases pz.dvd_or_dvd divides with h | h
  · rcases pz.dvd_or_dvd h with h | h
    · exact ndvd h
    · exact notDvd u u0 (by omega) h
  · exact notDvd b b0 (by omega) (pz.dvd_of_dvd_pow h)

theorem exp_rat_ne_rat (q : ℚ) (hq : q ≠ 0) (w : ℚ) : Real.exp q ≠ w :=
  fun h => irrational_exp_rat q hq ⟨w, h.symm⟩

theorem irrational_log_rat (q : ℚ) (pos : 0 < q) (hq : q ≠ 1) : Irrational (Real.log q) := by
  rintro ⟨w, hw⟩
  have qpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast pos
  have w0 : w ≠ 0 := by
    rintro rfl
    rw [Rat.cast_zero] at hw
    have one : (q : ℝ) = 1 := Real.eq_one_of_pos_of_log_eq_zero qpos hw.symm
    exact hq (by exact_mod_cast one)
  refine exp_rat_ne_rat w w0 q ?_
  rw [hw, Real.exp_log qpos]

theorem log_rat_ne_rat (q : ℚ) (pos : 0 < q) (hq : q ≠ 1) (w : ℚ) : Real.log q ≠ w :=
  fun h => irrational_log_rat q pos hq ⟨w, h.symm⟩

#print axioms irrational_exp_rat
#print axioms irrational_log_rat

end Feelite.ExpLogRationalIrrationality
