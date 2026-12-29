import RoundedPowerOverflowThreshold

namespace Feelite.RoundedPowerDriver

open Aeneas Aeneas.Std Result
open BoundarySpec
open BoundaryPowerSpec hiding Span Number Failure Outcome DivisionKind
open RestatementView (StoredValue stored ValidSlots)
open feelite.number (WideSlots)

private theorem zero_nearest_distance {x : ℚ} {n : ℤ} (h : HalfEvenNearest x n) :
    |x - n| ≤ 1/2 := by
  rcases h with strict | ⟨tie, _⟩
  · exact strict.le
  · exact tie.le

theorem rounded_zero_threshold {s : ℕ} {q r : ℚ} (rounds : Rounded s q r) :
    r = 0 ↔ 2 * |q| * (10 : ℚ)^s ≤ 1 := by
  let Q : ℚ := 10^s
  have qp : 0 < Q := by dsimp [Q]; positivity
  have scaled : |q * Q| = |q| * Q := by rw [abs_mul, abs_of_pos qp]
  change r = 0 ↔ 2 * |q| * Q ≤ 1
  constructor
  · intro zero
    obtain ⟨n, near, eq⟩ := rounds
    rw [zero] at eq
    have nz : (n : ℚ) = 0 := (div_eq_zero_iff.mp eq.symm).resolve_right qp.ne'
    have bound := zero_nearest_distance near
    change |q*Q - (n : ℚ)| ≤ 1/2 at bound
    rw [nz, sub_zero, scaled] at bound
    linarith
  · intro bound
    have distance : |q * Q| ≤ 1/2 := by rw [scaled]; linarith
    have witness : Rounded s q 0 := by
      refine ⟨0, ?_, by simp⟩
      change |q*Q - (0 : ℤ)| < 1/2 ∨
        (|q*Q - (0 : ℤ)| = 1/2 ∧ Even (0 : ℤ))
      simp only [Int.cast_zero, sub_zero]
      rcases lt_or_eq_of_le distance with strict | tie
      · exact Or.inl strict
      · exact Or.inr ⟨tie, ⟨0, by norm_num⟩⟩
    exact rounded_unique rounds witness

theorem rounded_half_quantum_tie {s : ℕ} {q r : ℚ} (rounds : Rounded s q r)
    (tie : 2 * |q| * (10 : ℚ)^s = 1) : r = 0 :=
  (rounded_zero_threshold rounds).2 tie.le

private theorem rounded_positive_of_nonneg {s : ℕ} {q r : ℚ}
    (rounds : Rounded s q r) (nonneg : 0 ≤ q) (nz : r ≠ 0) : 0 < r := by
  let Q : ℚ := 10^s
  have qp : 0 < Q := by dsimp [Q]; positivity
  obtain ⟨n, near, eq⟩ := rounds
  have nonnegN : 0 ≤ n := by
    by_contra bad
    have le : n ≤ -1 := by omega
    have leQ : (n : ℚ) ≤ -1 := by exact_mod_cast le
    have qQ : 0 ≤ q*Q := mul_nonneg nonneg qp.le
    have bound := (abs_le.mp (zero_nearest_distance near)).2
    change q*Q - (n : ℚ) ≤ 1/2 at bound
    linarith
  have npos : 0 < n := by
    by_contra bad
    have zero : n = 0 := by omega
    apply nz
    rw [eq, zero]
    simp
  rw [eq]
  exact div_pos (by exact_mod_cast npos) qp

theorem rounded_nonzero_sign {s : ℕ} {q r : ℚ} (rounds : Rounded s q r) (nz : r ≠ 0) :
    (0 < r ↔ 0 < q) ∧ (r < 0 ↔ q < 0) := by
  have nq : q ≠ 0 := by
    intro qz
    apply nz
    apply (rounded_zero_threshold rounds).2
    simp [qz]
  rcases lt_or_gt_of_ne nq with hn | hp
  · have rn := rounded_positive_of_nonneg (rounded_neg rounds) (neg_nonneg.mpr hn.le)
      (neg_ne_zero.mpr nz)
    have rneg : r < 0 := neg_pos.mp rn
    simp [hn, rneg, not_lt_of_ge hn.le, not_lt_of_ge rneg.le]
  · have rp := rounded_positive_of_nonneg rounds hp.le nz
    simp [hp, rp, not_lt_of_ge hp.le, not_lt_of_ge rp.le]

theorem rounded_nonzero_minimum {s : ℕ} {q r : ℚ} (rounds : Rounded s q r) (nz : r ≠ 0) :
    1 / (10 : ℚ)^s ≤ |r| := by
  obtain ⟨n, _, eq⟩ := rounds
  have nonzeroN : n ≠ 0 := by
    intro h
    apply nz
    simp [eq, h]
  have absN : (1 : ℤ) ≤ |n| := by
    have pos := abs_pos.mpr nonzeroN
    omega
  have absQ : (1 : ℚ) ≤ |(n : ℚ)| := by exact_mod_cast absN
  have Qp : 0 < (10 : ℚ)^s := by positivity
  rw [eq, abs_div, abs_of_pos Qp]
  exact div_le_div_of_nonneg_right absQ Qp.le

theorem rounded_nonzero_range {s : ℕ} {q r : ℚ} (rounds : Rounded s q r)
    (within : ¬ Overflows s q) (nz : r ≠ 0) :
    1 / (10 : ℚ)^s ≤ |r| ∧ |r| < (10 : ℚ)^38 :=
  ⟨rounded_nonzero_minimum rounds nz, lt_of_not_ge
    (fun ge => within ((operation_overflow_iff_of_rounded rounds).2 (Or.inr ge)))⟩

theorem rounded_zero_not_overflow {s : ℕ} {q r : ℚ} (rounds : Rounded s q r)
    (zero : r = 0) : ¬ Overflows s q := by
  have small := (rounded_zero_threshold rounds).1 zero
  rw [operation_overflow_iff_of_rounded rounds, zero, abs_zero]
  have powGe : (1 : ℚ) ≤ (10 : ℚ)^s := one_le_pow₀ (by norm_num)
  have larger := mul_le_mul_of_nonneg_right powGe (abs_nonneg q)
  have L : (1 : ℚ) ≤ 10^38 := by norm_num
  rw [not_or]
  constructor <;> intro ge <;> nlinarith

theorem operate_number_zero_and_range (target : PowerOperation.OperationTarget)
    {slots : WideSlots}
    {stops : ℕ → Bool} {span : Span} {base exponent : Option Number}
    {scale : DecimalScale} {remaining left : Usize} {n : Number}
    (hs : scale.val ≤ 38) (hr : remaining.val ≤ 2 ^ 20)
    {out : WideSlots}
    (validSlots : ValidSlots slots)
    (run : PowerOperation.operate slots stops span base exponent scale remaining =
      .ok ((.value (some n), left), out)) :
  ValidSlots out ∧ (∃ nv, RestatementView.stored n = nv ∧ ∃ (b e : Number) (bv ev : StoredValue) (k : ℤ),
        base = some b ∧ exponent = some e ∧ RestatementView.stored b = bv ∧ RestatementView.stored e = ev ∧ value ev = (k : ℚ) ∧
      |k| ≤ 999999999 ∧ (value bv ≠ 0 ∨ 0 < k) ∧
      (value nv = 0 ↔ 2 * |value bv ^ k| * (10 : ℚ)^scale.val ≤ 1) ∧
      (value nv ≠ 0 → (1 / (10 : ℚ)^38 ≤ |value nv| ∧ |value nv| < (10 : ℚ)^38) ∧
        (0 < value nv ↔ 0 < value bv ^ k) ∧ (value nv < 0 ↔ value bv ^ k < 0))) := by
  obtain ⟨validOut, nv, rn, b, e, bv, ev, k, be, ee, rb, re, int, range, valid, rounds, within, _⟩ :=
    PowerOperation.operate_returned_number target hs hr validSlots run
  refine ⟨validOut, nv, rn, b, e, bv, ev, k, be, ee, rb, re, int, range, valid,
    rounded_zero_threshold rounds, ?_⟩
  intro nz
  obtain ⟨lower, upper⟩ := rounded_nonzero_range rounds within nz
  have powLe : (10 : ℚ)^scale.val ≤ (10 : ℚ)^38 := pow_le_pow_right₀ (by norm_num) hs
  have quantumLe : 1 / (10 : ℚ)^38 ≤ 1 / (10 : ℚ)^scale.val :=
    one_div_le_one_div_of_le (by positivity) powLe
  exact ⟨⟨quantumLe.trans lower, upper⟩, rounded_nonzero_sign rounds nz⟩

theorem zero_threshold_controls {a b c d e f : ℚ}
    (ha : Rounded 0 ((2 : ℚ) ^ (-1 : ℤ)) a)
    (hb : Rounded 0 ((-2 : ℚ) ^ (-1 : ℤ)) b)
    (hc : Rounded 0 ((4 : ℚ) ^ (-1 : ℤ)) c)
    (hd : Rounded 0 ((3/2 : ℚ) ^ (-1 : ℤ)) d)
    (he : Rounded 0 ((-3/2 : ℚ) ^ (-1 : ℤ)) e)
    (hf : Rounded 38 (1/(2*10^38)) f) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d ≠ 0 ∧ e ≠ 0 ∧ f = 0 := by
  rw [rounded_zero_threshold ha, rounded_zero_threshold hb, rounded_zero_threshold hc,
    ne_eq, rounded_zero_threshold hd, ne_eq, rounded_zero_threshold he, rounded_zero_threshold hf]
  norm_num

#print axioms rounded_zero_threshold
#print axioms rounded_half_quantum_tie
#print axioms rounded_nonzero_sign
#print axioms rounded_nonzero_minimum
#print axioms rounded_nonzero_range
#print axioms rounded_zero_not_overflow
#print axioms operate_number_zero_and_range
#print axioms zero_threshold_controls

end Feelite.RoundedPowerDriver
