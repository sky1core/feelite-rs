import SeparatedSumBandSpec

namespace Feelite.SeparatedSumBand

open SeparatedSumBandSpec

private theorem earlier_term_lt (term : Int × Nat) (k : Nat)
    (coefficient : term.1.natAbs < 2 ^ 256) (gap : term.2 + 98 ≤ k) :
    (term.1 * 10 ^ term.2).natAbs < 2 ^ 256 * 10 ^ (k - 98) := by
  rw [Int.natAbs_mul, Int.natAbs_pow]
  change term.1.natAbs * 10 ^ term.2 < 2 ^ 256 * 10 ^ (k - 98)
  calc
    _ < 2 ^ 256 * 10 ^ term.2 :=
      Nat.mul_lt_mul_of_pos_right coefficient (Nat.pow_pos (by decide))
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

private theorem contribution_le (terms : List (Int × Nat)) (bound : Nat)
    (term_bound : ∀ t ∈ terms, (t.1 * 10 ^ t.2).natAbs ≤ bound) :
    (contribution terms).natAbs ≤ terms.length * bound := by
  induction terms with
  | nil => simp [contribution]
  | cons term rest ih =>
    have head := term_bound term List.mem_cons_self
    have tail := ih (fun t ht => term_bound t (List.mem_cons_of_mem _ ht))
    change (term.1 * 10 ^ term.2 + contribution rest).natAbs ≤ (rest.length + 1) * bound
    calc
      _ ≤ (term.1 * 10 ^ term.2).natAbs + (contribution rest).natAbs := Int.natAbs_add_le _ _
      _ ≤ bound + rest.length * bound := Nat.add_le_add head tail
      _ = _ := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem earlier_contribution_lt (terms : List (Int × Nat)) (k : Nat)
    (earlier : Earlier terms k) : (contribution terms).natAbs < 10 ^ k := by
  by_cases gap : 98 ≤ k
  · have hpow : 0 < (10 : Nat) ^ (k - 98) := Nat.pow_pos (by decide)
    calc
      _ ≤ terms.length * (2 ^ 256 * 10 ^ (k - 98)) :=
        contribution_le terms _ fun t ht => by
          obtain ⟨coefficient, term_gap⟩ := earlier.2 t ht
          exact (earlier_term_lt t k coefficient term_gap).le
      _ < (2 ^ 64 * 2 ^ 256) * 10 ^ (k - 98) := by
        rw [mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right earlier.1 (Nat.mul_pos (by decide) hpow)
      _ ≤ 10 ^ 98 * 10 ^ (k - 98) := Nat.mul_le_mul_right _ (by decide)
      _ = 10 ^ k := by rw [← pow_add, show 98 + (k - 98) = k by omega]
  · cases terms with
    | nil => simp [contribution]
    | cons term rest =>
      have h := (earlier.2 term List.mem_cons_self).2
      omega

theorem dominant : Dominance := by
  intro terms k last earlier last_nonzero total_zero
  have earlier_lt := earlier_contribution_lt terms k earlier
  have last_ge : 10 ^ k ≤ (last * 10 ^ k).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
    change 10 ^ k ≤ last.natAbs * 10 ^ k
    exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr last_nonzero)
  have cancel : contribution terms = -(last * 10 ^ k) := by
    simpa only [add_sub_cancel_right, zero_sub] using
      congrArg (fun n => n - last * 10 ^ k) total_zero
  rw [cancel, Int.natAbs_neg] at earlier_lt
  exact (Nat.not_lt_of_ge last_ge) earlier_lt

end Feelite.SeparatedSumBand
