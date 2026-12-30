import RoundedPowerDriverValue
import RoundedPowerDriverProof

namespace Feelite.RoundedPowerDriver

open BoundarySpec


private theorem boundary_count_even (s : ℕ) : Even ((10 : ℤ) ^ (38+s)) := by
  have e : 38+s = (37+s)+1 := by omega
  rw [e, pow_succ]
  exact Even.mul_left (by decide : Even (10 : ℤ)) _

private theorem negative_operation_overflow_iff (s : ℕ) (q : ℚ) :
    Overflows s (-q) ↔ Overflows s q :=
  ⟨fun h => by simpa using overflows_neg h, overflows_neg⟩

theorem operation_boundary_exact (s : ℕ) :
    Rounded s ((10 : ℚ)^38) ((10 : ℚ)^38) ∧
    Rounded s (-(10 : ℚ)^38) (-(10 : ℚ)^38) ∧
    Overflows s ((10 : ℚ)^38) ∧ Overflows s (-(10 : ℚ)^38) := by
  let n : ℤ := 10 ^ (38+s)
  have nz : (10 : ℚ)^s ≠ 0 := by positivity
  have nc : (n : ℚ) = (10 : ℚ)^38 * (10 : ℚ)^s := by
    simp [n, pow_add]
    norm_num
  have h : Rounded s ((10 : ℚ)^38) ((10 : ℚ)^38) := by
    refine ⟨n, Or.inl ?_, ?_⟩
    · rw [nc, sub_self, abs_zero]
      norm_num
    · rw [nc, mul_div_cancel_right₀ _ nz]
  have over : Overflows s ((10 : ℚ)^38) := by
    left
    rw [abs_of_pos (by positivity)]
  exact ⟨h, rounded_neg h, over, overflows_neg over⟩

theorem operation_boundary_tie_up (s : ℕ) :
    let L : ℚ := 10^38
    let q := L - 1/(2*10^s)
    |q| < L ∧ Rounded s q L ∧ Rounded s (-q) (-L) ∧ Overflows s q ∧ Overflows s (-q) := by
  dsimp only
  let n : ℤ := 10 ^ (38+s)
  let Q : ℚ := 10^s
  let L : ℚ := 10^38
  have qpos : 0 < Q := by dsimp [Q]; positivity
  have one : 1 ≤ Q := by dsimp [Q]; exact one_le_pow₀ (by norm_num)
  have nc : (n : ℚ) = L * Q := by
    simp [n, L, Q, pow_add]
    norm_num
  have scaled : (L - 1/(2*Q))*Q - (n : ℚ) = -(1/2) := by
    rw [nc]
    field_simp
    ring
  have h : Rounded s (L - 1/(2*Q)) L := by
    refine ⟨n, Or.inr ⟨?_, boundary_count_even s⟩, ?_⟩
    · change |(L - 1/(2*Q))*Q - (n : ℚ)| = 1/2
      rw [scaled, abs_neg, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1/2)]
    · change L = (n : ℚ) / Q
      rw [nc, mul_div_cancel_right₀ _ qpos.ne']
  have lo : 0 ≤ L - 1/(2*Q) := by
    have le : (1 : ℚ)/(2*Q) ≤ 1 := div_le_self (by norm_num) (by linarith)
    have l : 1 ≤ L := by norm_num [L]
    linarith
  have upper : |L - 1/(2*Q)| < L := by
    rw [abs_of_nonneg lo]
    have pos : (0 : ℚ) < 1/(2*Q) := by positivity
    linarith
  have over : Overflows s (L - 1/(2*Q)) := by
    apply (operation_overflow_iff_of_rounded h).2
    right
    rw [abs_of_nonneg (by norm_num [L])]
  exact ⟨upper, h, rounded_neg h, over, overflows_neg over⟩

theorem operation_boundary_tie_down (s : ℕ) :
    let L : ℚ := 10^38
    let q := L - 3/(2*10^s)
    let r := L - 2/(10^s)
    Rounded s q r ∧ Rounded s (-q) (-r) ∧ ¬ Overflows s q ∧ ¬ Overflows s (-q) := by
  dsimp only
  let n : ℤ := 10 ^ (38+s) - 2
  let Q : ℚ := 10^s
  let L : ℚ := 10^38
  have qpos : 0 < Q := by dsimp [Q]; positivity
  have one : 1 ≤ Q := by dsimp [Q]; exact one_le_pow₀ (by norm_num)
  have nc : (n : ℚ) = L * Q - 2 := by
    simp [n, L, Q, pow_add]
    norm_num
  have scaled : (L - 3/(2*Q))*Q - (n : ℚ) = 1/2 := by
    rw [nc]
    field_simp
    ring
  have h : Rounded s (L - 3/(2*Q)) (L - 2/Q) := by
    refine ⟨n, Or.inr ⟨?_, (boundary_count_even s).sub (by decide : Even (2 : ℤ))⟩, ?_⟩
    · change |(L - 3/(2*Q))*Q - (n : ℚ)| = 1/2
      rw [scaled, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1/2)]
    · change L - 2/Q = (n : ℚ)/Q
      rw [nc, sub_div, mul_div_cancel_right₀ _ qpos.ne']
  have lo : 0 ≤ L - 3/(2*Q) := by
    have le : (3 : ℚ)/(2*Q) ≤ 3 := div_le_self (by norm_num) (by linarith)
    have l : 3 ≤ L := by norm_num [L]
    linarith
  have rl : 0 ≤ L - 2/Q := by
    have le : (2 : ℚ)/Q ≤ 2 := div_le_self (by norm_num) one
    have l : 2 ≤ L := by norm_num [L]
    linarith
  have notOver : ¬ Overflows s (L - 3/(2*Q)) := by
    intro over
    rcases (operation_overflow_iff_of_rounded h).mp over with a | b
    · rw [abs_of_nonneg lo] at a
      have pos : (0 : ℚ) < 3/(2*Q) := by positivity
      linarith
    · rw [abs_of_nonneg rl] at b
      have pos : (0 : ℚ) < 2/Q := by positivity
      linarith
  exact ⟨h, rounded_neg h, notOver, fun over => notOver ((negative_operation_overflow_iff s _).mp over)⟩

#print axioms operation_boundary_exact
#print axioms operation_boundary_tie_up
#print axioms operation_boundary_tie_down

end Feelite.RoundedPowerDriver
