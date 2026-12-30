import PowerPrefixMultiplyDefs

namespace Feelite.PowerPrefixMultiply

open PowerPrefixMultiplySpec

private theorem append_mod_pow {i k low d : Nat} (hi : i ≤ k) :
    (low + d * 10 ^ k) % 10 ^ i = low % 10 ^ i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.pow_add, Nat.mul_left_comm d, Nat.add_mul_mod_self_left]

private theorem append_preserves_digit {i k low d : Nat} (hi : i < k) :
    (low + d * 10 ^ k) / 10 ^ i % 10 = low / 10 ^ i % 10 := by
  rw [← Nat.mod_mul_right_div_self _ (10 ^ i) 10,
    ← Nat.mod_mul_right_div_self low (10 ^ i) 10, ← Nat.pow_succ,
    append_mod_pow (Nat.succ_le_of_lt hi)]

private theorem discarded_next {p k low d : Nat} {lost : Bool} {before : Digits}
    (hp : 0 < p) (h : Packed p k low lost before) :
    dropFlag p k lost before = true ↔ (low + d * 10 ^ k) % 10 ^ (k + 1 - p) ≠ 0 := by
  rw [append_mod_pow (show k + 1 - p ≤ k by omega)]
  by_cases hpk : p ≤ k
  · have hslot := Nat.mod_eq_sub_mod hpk
    have hdrop := h.digits (k - p) (Nat.le_refl _) (by omega)
    have hcut : k + 1 - p = (k - p) + 1 := by omega
    have hpow : (10 : Nat) ^ (k - p) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
    rw [dropFlag, ite_eq_left hpk, hslot, hdrop, Bool.or_eq_true_iff, decide_eq_true_eq,
      h.discarded, hcut, Nat.mod_pow_succ]
    simp only [ne_eq, Nat.add_eq_zero_iff, Nat.mul_eq_zero, hpow, false_or, not_and_or]
  · have hcut : k + 1 - p = k - p := by omega
    rw [dropFlag, ite_eq_right hpk, hcut]
    exact h.discarded

theorem packed_next {p k low d : Nat} {lost : Bool} {before after : Digits}
    (hp : 0 < p) (h : Packed p k low lost before) (hd : d < 10)
    (hw : Written before after (k % p) d) :
    Packed p (k + 1) (low + d * 10 ^ k) (dropFlag p k lost before) after := by
  refine ⟨hw.1.trans h.size, ?_, ?_, discarded_next hp h⟩
  · rw [Nat.pow_succ, Nat.mul_comm (10 ^ k) 10]
    calc
      low + d * 10 ^ k < 10 ^ k + d * 10 ^ k := Nat.add_lt_add_right h.bound _
      _ = (1 + d) * 10 ^ k := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ 10 * 10 ^ k := Nat.mul_le_mul_right _ (by omega)
  · intro i hi hik
    rw [hw.2 (i % p) (h.size.symm ▸ Nat.mod_lt i hp)]
    by_cases hik' : i = k
    · subst i
      rw [ite_eq_left rfl, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt h.bound, Nat.zero_add, Nat.mod_eq_of_lt hd]
    · have hlt : i < k := by omega
      have hslot : i % p ≠ k % p := by
        intro heq
        have hgap := Nat.ModEq.add_le_of_lt heq hlt
        omega
      rw [ite_eq_right hslot, append_preserves_digit hlt, h.digits i (by omega) hlt]

private theorem sum_digits_mod_pow (v m : Nat) :
    (∑ i ∈ Finset.range m, v / 10 ^ i % 10 * 10 ^ i) = v % 10 ^ m := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.pow_zero, Nat.mod_one]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ, Nat.mul_comm (10 ^ m)]

theorem packed_correct {p n v : Nat} {lost : Bool} {out : Digits}
    (hp : 0 < p) (h : Packed p n v lost out) (hn : 0 < n)
    (lower : 10 ^ (n - 1) ≤ v) : Correct v p n lost out := by
  refine ⟨h.size, ⟨hn, lower, h.bound⟩, h.digits, ?_, h.discarded⟩
  have hquot : v / 10 ^ (n - p) < 10 ^ (n - (n - p)) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).2
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.sub_lt hn hp).le]
    exact h.bound
  unfold readPrefix
  rw [h.size]
  calc
    _ = ∑ i ∈ Finset.range (n - (n - p)), v / 10 ^ (n - p) / 10 ^ i % 10 * 10 ^ i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [h.digits (n - p + i) (Nat.le_add_right _ _) (by omega),
        Nat.div_div_eq_div_mul, Nat.pow_add]
    _ = (v / 10 ^ (n - p)) % 10 ^ (n - (n - p)) := sum_digits_mod_pow _ _
    _ = _ := Nat.mod_eq_of_lt hquot

end Feelite.PowerPrefixMultiply
