import DivisionWordProofs

namespace Feelite.DivisionProof

open Aeneas Aeneas.Std Result
open Feelite.DivisionCorePremises Feelite.DivisionSpec
open feelite_decnum

private theorem wordsValue_set_of_add (xs : List U64) (i : Nat) (hi : i < xs.length)
    (v : U64) (increment : Nat) (hv : v.val = xs[i].val + increment) :
    wordsValue (xs.set i v) = wordsValue xs + increment * radix ^ i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [hv]; omega
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      simp only [List.set_cons_succ, words_cons, pow_succ]
      rw [ih i hi' hv]
      ring

theorem quotient_set_bit {w : Usize} (q : Array U64 w) (i : Usize) (bit : U32)
    (hi : i.val < q.length) (hb : bit.val < 64)
    (hzero : (q.val[i.val]!).val % 2 ^ (bit.val + 1) = 0) :
    ∃ out, (do
      let mask ← 1#u64 <<< bit
      let word ← Array.index_usize q i
      Array.update q i (word ||| mask)) = .ok out ∧
      wordsValue out.val = wordsValue q.val + (2 ^ bit.val) * radix ^ i.val ∧
      (out.val[i.val]!).val % 2 ^ bit.val = 0 ∧
      (∀ j : Nat, j < i.val → out.val[j]! = q.val[j]!) := by
  rw [getElem!_pos q.val i.val hi] at hzero
  obtain ⟨mask, hmask, hmv, _⟩ := checked (U64.ShiftLeft_spec 1#u64 bit hb)
  obtain ⟨word, hw, hwv⟩ := checked (Array.index_usize_spec q i hi)
  have hm : mask.val = 2 ^ bit.val := by
    rw [hmv, Nat.shiftLeft_eq]
    rw [show (1#u64).val = 1 by rfl, show U64.size = radix by simp [U64.size, U64.numBits, radix]]
    rw [one_mul, Nat.mod_eq_of_lt]
    exact Nat.pow_lt_pow_right (by decide) hb
  have hr : word.val = (word.val / 2 ^ (bit.val + 1)) <<< (bit.val + 1) := by
    rw [Nat.shiftLeft_eq, mul_comm]
    have h := Nat.mod_add_div word.val (2 ^ (bit.val + 1))
    rw [hwv] at h ⊢
    omega
  have hor : (word ||| mask).val = word.val + 2 ^ bit.val := by
    change word.val ||| mask.val = _
    rw [hm]
    conv_lhs => rw [hr]
    rw [← Nat.shiftLeft_add_eq_or_of_lt (by
      exact Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat)) (Nat.lt_succ_self bit.val)), ← hr]
  obtain ⟨out, hrun, he⟩ := checked (Array.update_spec q i (word ||| mask) hi)
  refine ⟨out, ?_, ?_, ?_, ?_⟩
  · simp only [hmask, hw, Std.bind_tc_eq, Std.bind_ok, hrun]
  · rw [he]
    rw [Array.set_val_eq]
    apply wordsValue_set_of_add q.val i.val hi
    rw [hor, hwv]
  · subst out
    rw [← Array.getElem!_Nat_eq, Array.getElem!_Nat_set_eq q i i.val (word ||| mask) ⟨rfl, hi⟩, hor]
    have hd : 2 ^ bit.val ∣ word.val := by
      rw [hwv]
      exact (Nat.pow_dvd_pow _ (Nat.le_succ _)).trans (Nat.dvd_of_mod_eq_zero hzero)
    exact Nat.mod_eq_zero_of_dvd (dvd_add hd (dvd_refl _))
  · subst out
    intro j hj
    have hjl : j < q.val.length := hj.trans hi
    have hje : j ≠ i.val := hj.ne
    simpa only [Array.getElem!_Nat_eq] using Array.getElem!_Nat_set_ne q i j (word ||| mask) hje.symm

end Feelite.DivisionProof
