import PowerPrefixMultiplyDefs

namespace Feelite.PowerPrefixMultiply

open PowerPrefixMultiplySpec

private theorem mem_diagonal_iff {m n k i : Nat} (hm : 0 < m) (hn : 0 < n) :
    i ∈ Finset.Ico (k - (n - 1)) (min k (m - 1) + 1) ↔
      i < m ∧ i ≤ k ∧ k - i < n := by
  rw [Finset.mem_Ico]
  omega

theorem product_eq {a b : Digits} (ha : Positive a) (hb : Positive b) :
    partialProduct a b (a.val.length + b.val.length - 1) = value a * value b := by
  have haLen := ha.1
  have hbLen := hb.1
  rw [partialProduct, value, value, Finset.sum_mul_sum]
  simp only [diagonal, Finset.sum_mul]
  rw [Finset.sum_sigma', ← Finset.sum_product']
  refine Finset.sum_bij' (fun p _ => (p.2, p.1 - p.2))
    (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have h := (mem_diagonal_iff haLen hbLen).mp (Finset.mem_sigma.mp hp).2
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h.1, Finset.mem_range.mpr h.2.2⟩
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    have hk : i + j < a.val.length + b.val.length - 1 := by omega
    have hi : i < a.val.length ∧ i ≤ i + j ∧ (i + j) - i < b.val.length := by omega
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hk, (mem_diagonal_iff haLen hbLen).mpr hi⟩
  · rintro ⟨k, i⟩ hp
    have hi := ((mem_diagonal_iff haLen hbLen).mp (Finset.mem_sigma.mp hp).2).2.1
    change i ≤ k at hi
    have hki : i + (k - i) = k := by omega
    change (⟨i + (k - i), i⟩ : Sigma fun _ : Nat => Nat) = ⟨k, i⟩
    rw [hki]
  · rintro ⟨i, j⟩ _
    simp
  · rintro ⟨k, i⟩ hp
    have hi := ((mem_diagonal_iff haLen hbLen).mp (Finset.mem_sigma.mp hp).2).2.1
    change i ≤ k at hi
    have hki : i + (k - i) = k := by omega
    change digit a i * digit b (k - i) * 10 ^ k =
      digit a i * 10 ^ i * (digit b (k - i) * 10 ^ (k - i))
    calc
      _ = digit a i * digit b (k - i) * (10 ^ i * 10 ^ (k - i)) := by
        rw [← pow_add, hki]
      _ = _ := by ac_rfl

private theorem digit_sum_lt (xs : Digits) (h : Positive xs) (n : Nat) :
    (∑ i ∈ Finset.range n, digit xs i * 10 ^ i) < 10 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hd : digit xs n ≤ 9 := Nat.le_of_lt_succ (h.2.1 n)
    have hterm := Nat.mul_le_mul_right (10 ^ n) hd
    omega

theorem decimal_bounds {xs : Digits} (h : Positive xs) :
    10 ^ (xs.val.length - 1) ≤ value xs ∧ value xs < 10 ^ xs.val.length := by
  have hlen := h.1
  have hi : xs.val.length - 1 ∈ Finset.range xs.val.length :=
    Finset.mem_range.mpr (by omega)
  have htop : 1 ≤ digit xs (xs.val.length - 1) := h.2.2
  refine ⟨?_, digit_sum_lt xs h xs.val.length⟩
  calc
    10 ^ (xs.val.length - 1) ≤ digit xs (xs.val.length - 1) * 10 ^ (xs.val.length - 1) := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (10 ^ (xs.val.length - 1)) htop
    _ ≤ value xs :=
      Finset.single_le_sum (f := fun i => digit xs i * 10 ^ i) (fun _ _ => Nat.zero_le _) hi

theorem diagonal_bound {a b : Digits} (ha : Positive a) (hb : Positive b) (k : Nat) :
    diagonal a b k ≤ 81 * min a.val.length b.val.length := by
  have haLen := ha.1
  have hbLen := hb.1
  let indices := Finset.Ico (k - (b.val.length - 1)) (min k (a.val.length - 1) + 1)
  have hcard : indices.card ≤ min a.val.length b.val.length := by
    dsimp [indices]
    rw [Nat.card_Ico]
    omega
  calc
    diagonal a b k ≤ ∑ _i ∈ indices, (81 : Nat) := by
      apply Finset.sum_le_sum
      intro i _
      exact Nat.mul_le_mul (Nat.le_of_lt_succ (ha.2.1 i)) (Nat.le_of_lt_succ (hb.2.1 (k - i)))
    _ = 81 * indices.card := by
      rw [Finset.sum_const_nat (fun _ _ => rfl)]
      exact Nat.mul_comm _ _
    _ ≤ 81 * min a.val.length b.val.length := Nat.mul_le_mul_left 81 hcard

end Feelite.PowerPrefixMultiply
