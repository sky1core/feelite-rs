import PowerPrefixMultiplyMath

namespace Feelite.BoundIncrementMath

open Aeneas.Std (Slice U8)
open PowerPrefixMultiplySpec
open scoped BigOperators

/-- The first `k` nines have been cleared, and every later digit is unchanged. -/
def Carry (before current : Digits) (k : Nat) : Prop :=
  current.val.length = before.val.length ∧
  k ≤ before.val.length ∧
  (∀ j, j < k → digit before j = 9 ∧ digit current j = 0) ∧
  (∀ j, k ≤ j → j < before.val.length → digit current j = digit before j)

theorem set_length (s : Digits) (i : Nat) (d : U8) :
    (s.setAtNat i d).val.length = s.val.length :=
  Slice.setAtNat_length s i d

theorem digit_get (s : Digits) (i : Nat) (hi : i < s.val.length) :
    digit s i = (s.val[i]!).val := by
  simp only [digit, dite_eq_left hi, getElem!_pos s.val i hi]

theorem digit_set (s : Digits) (i : Nat) (d : U8) (hi : i < s.val.length)
    (j : Nat) :
    digit (s.setAtNat i d) j = if j = i then d.val else digit s j := by
  by_cases hj : j < s.val.length
  · have hj' : j < (s.setAtNat i d).val.length := by
      simpa only [set_length] using hj
    rw [digit_get _ _ hj', digit_get _ _ hj,
      Slice.getElem!_Nat_setAtNat s i j d hi]
    by_cases hji : j = i <;> simp only [hji, ite_true, ite_false]
  · have hj' : ¬j < (s.setAtNat i d).val.length := by
      simpa only [set_length] using hj
    have hji : j ≠ i := by
      intro h
      exact hj (h.symm ▸ hi)
    simp only [digit, dite_eq_right hj', dite_eq_right hj, ite_eq_right hji]

private theorem nines_sum (k : Nat) :
    (∑ i ∈ Finset.range k, (9 : Nat) * 10 ^ i) + 1 = 10 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem carry_value {b c : Digits} {k : Nat} (h : Carry b c k) :
    value c + 10 ^ k = value b + 1 := by
  rcases h with ⟨hlen, hk, hfront, hback⟩
  have hnines :
      (∑ i ∈ Finset.range k, digit b i * 10 ^ i) + 1 = 10 ^ k := by
    have hsum :
        (∑ i ∈ Finset.range k, digit b i * 10 ^ i) =
          ∑ i ∈ Finset.range k, (9 : Nat) * 10 ^ i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [(hfront i (Finset.mem_range.mp hi)).1]
    rw [hsum]
    exact nines_sum k
  have hzero : (∑ i ∈ Finset.range k, digit c i * 10 ^ i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [(hfront i (Finset.mem_range.mp hi)).2, Nat.zero_mul]
  have htail :
      (∑ i ∈ Finset.range (b.val.length - k), digit c (k + i) * 10 ^ (k + i)) =
        ∑ i ∈ Finset.range (b.val.length - k), digit b (k + i) * 10 ^ (k + i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [hback (k + i) (by omega) (by omega)]
  have hlength : k + (b.val.length - k) = b.val.length := by omega
  have hb : value b =
      (∑ i ∈ Finset.range k, digit b i * 10 ^ i) +
        ∑ i ∈ Finset.range (b.val.length - k), digit b (k + i) * 10 ^ (k + i) := by
    simpa only [value, hlength] using
      (Finset.sum_range_add (fun i => digit b i * 10 ^ i) k (b.val.length - k))
  have hc : value c =
      (∑ i ∈ Finset.range k, digit c i * 10 ^ i) +
        ∑ i ∈ Finset.range (b.val.length - k), digit c (k + i) * 10 ^ (k + i) := by
    simpa only [value, hlen, hlength] using
      (Finset.sum_range_add (fun i => digit c i * 10 ^ i) k (b.val.length - k))
  rw [hb, hc, hzero, htail]
  omega

theorem value_set_succ (c : Digits) (k : Nat) (d : U8)
    (hk : k < c.val.length) (hd : d.val = digit c k + 1) :
    value (c.setAtNat k d) = value c + 10 ^ k := by
  unfold value
  rw [set_length]
  calc
    (∑ j ∈ Finset.range c.val.length, digit (c.setAtNat k d) j * 10 ^ j) =
        ∑ j ∈ Finset.range c.val.length,
          (digit c j * 10 ^ j + if j = k then 10 ^ k else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [digit_set c k d hk j]
      by_cases hj : j = k
      · subst j
        simp only [ite_true, hd, Nat.add_mul, Nat.one_mul]
      · simp only [hj, ite_false, Nat.add_zero]
    _ = (∑ j ∈ Finset.range c.val.length, digit c j * 10 ^ j) + 10 ^ k := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_range, ite_eq_left hk]

theorem finish_digit {b c : Digits} {k : Nat} (hb : Positive b)
    (hc : Carry b c k) (hk : k < b.val.length) (hlt : digit c k < 9)
    (d : U8) (hd : d.val = digit c k + 1) :
    Positive (c.setAtNat k d) ∧
      value (c.setAtNat k d) = value b + 1 ∧
      value b + 1 < 10 ^ b.val.length := by
  have hk' : k < c.val.length := by simpa only [hc.1] using hk
  have hlen : (c.setAtNat k d).val.length = b.val.length :=
    (set_length c k d).trans hc.1
  have hdecimal : ∀ j, digit c j < 10 := by
    intro j
    by_cases hj : j < k
    · rw [(hc.2.2.1 j hj).2]
      decide
    · by_cases hj' : j < b.val.length
      · rw [hc.2.2.2 j (by omega) hj']
        exact hb.2.1 j
      · have hjc : ¬j < c.val.length := by simpa only [hc.1] using hj'
        simp only [digit, dite_eq_right hjc]
        decide
  have hp : Positive (c.setAtNat k d) := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hlen] using hb.1
    · intro j
      rw [digit_set c k d hk' j]
      split_ifs
      · omega
      · exact hdecimal j
    · rw [hlen, digit_set c k d hk' (b.val.length - 1)]
      by_cases htop : b.val.length - 1 = k
      · rw [ite_eq_left htop]
        omega
      · rw [ite_eq_right htop, hc.2.2.2 (b.val.length - 1) (by omega) (by omega)]
        exact hb.2.2
  have hv : value (c.setAtNat k d) = value b + 1 := by
    rw [value_set_succ c k d hk' hd]
    exact carry_value hc
  refine ⟨hp, hv, ?_⟩
  have hbound := (PowerPrefixMultiply.decimal_bounds hp).2
  simpa only [hv, hlen] using hbound

theorem finish_all_nines {b c : Digits} (hb : Positive b)
    (hc : Carry b c b.val.length) :
    Positive (c.setAtNat (b.val.length - 1) 1#u8) ∧
      value (c.setAtNat (b.val.length - 1) 1#u8) = 10 ^ (b.val.length - 1) ∧
      value b + 1 = 10 ^ b.val.length := by
  have hnonempty := hb.1
  have hk : b.val.length - 1 < c.val.length := by
    rw [hc.1]
    omega
  have hlen : (c.setAtNat (b.val.length - 1) 1#u8).val.length = b.val.length :=
    (set_length c (b.val.length - 1) 1#u8).trans hc.1
  have hzero : ∀ j, digit c j = 0 := by
    intro j
    by_cases hj : j < b.val.length
    · exact (hc.2.2.1 j hj).2
    · have hjc : ¬j < c.val.length := by simpa only [hc.1] using hj
      simp only [digit, dite_eq_right hjc]
  have hvzero : value c = 0 := by
    unfold value
    apply Finset.sum_eq_zero
    intro j _
    rw [hzero j, Nat.zero_mul]
  have hd : (1#u8).val = digit c (b.val.length - 1) + 1 := by
    simpa only [hzero, Nat.zero_add] using (show (1#u8).val = 1 from rfl)
  have hp : Positive (c.setAtNat (b.val.length - 1) 1#u8) := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hlen] using hnonempty
    · intro j
      rw [digit_set c (b.val.length - 1) 1#u8 hk j]
      split_ifs
      · change (1 : Nat) < 10
        decide
      · rw [hzero]
        decide
    · rw [hlen, digit_set c (b.val.length - 1) 1#u8 hk (b.val.length - 1), ite_eq_left rfl]
      change 0 < (1 : Nat)
      decide
  refine ⟨hp, ?_, ?_⟩
  · simpa only [hvzero, Nat.zero_add] using
      (value_set_succ c (b.val.length - 1) 1#u8 hk hd)
  · simpa only [hvzero, Nat.zero_add] using (carry_value hc).symm

end Feelite.BoundIncrementMath
