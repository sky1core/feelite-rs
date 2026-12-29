import DivisionCarry

namespace Feelite.QuantumModelAppend

open Aeneas Aeneas.Std Result ControlFlow
open Feelite.DivisionSpec Feelite.DivisionCorePremises Feelite.DivisionProof
open feelite_decnum

private theorem strip_word_correct (n : U64) (hn : 0 < n.val) (small : n.val < 10 ^ 19) :
    decimal_factors.strip_word_trailing_zeros n ⦃ out =>
      0 < out.1.val ∧ out.1.val % 10 ≠ 0 ∧ out.1.val * 10 ^ out.2.val = n.val ⦄ := by
  unfold decimal_factors.strip_word_trailing_zeros decimal_factors.strip_u64_trailing_zeros
    decimal_factors.strip_u64_trailing_zeros_loop
  have nonzero : (n != 0#u64) = true := by
    rw [bne_iff_ne]
    intro eq
    rw [eq, show (0#u64).val = 0 by rfl] at hn
    omega
  simp only [nonzero, massert, ite_true, Std.bind_ok]
  let inv (s : U64 × U32) := 0 < s.1.val ∧ s.1.val * 10 ^ s.2.val = n.val
  refine loop.spec_decr_nat (fun s : U64 × U32 => s.1.val) inv
    (fun out => 0 < out.1.val ∧ out.1.val % 10 ≠ 0 ∧ out.1.val * 10 ^ out.2.val = n.val)
    (fun (word, removed) =>
      decimal_factors.strip_u64_trailing_zeros_loop.body core.num.U64.MAX word removed)
    (n, 0#u32) ?_ ?_
  · rintro ⟨word, removed⟩ ⟨positive, value⟩
    change 0 < word.val at positive
    change word.val * 10 ^ removed.val = n.val at value
    have count : removed.val < 19 := by
      by_contra! large
      have power := Nat.pow_le_pow_right (by decide : 0 < 10) large
      have product := Nat.le_mul_of_pos_left (10 ^ removed.val) positive
      omega
    have below : core.convert.num.FromU64U32.from removed < core.num.U64.MAX := by
      change (core.convert.num.FromU64U32.from removed).val < core.num.U64.MAX.val
      rw [core.convert.num.FromU64U32.from_val_eq, show core.num.U64.MAX.val = 2 ^ 64 - 1 by rfl]
      omega
    have nonzero : (word != 0#u64) = true := by
      rw [bne_iff_ne]
      intro eq
      rw [eq, show (0#u64).val = 0 by rfl] at positive
      omega
    unfold decimal_factors.strip_u64_trailing_zeros_loop.body core.num.U64.is_multiple_of
      UScalar.is_multiple_of
    simp only [Std.lift, Std.bind_ok, below, ite_true, nonzero,
      show (10#u64).val = 10 by rfl, beq_iff_eq]
    by_cases multiple : word.val % 10 = 0
    · rw [ite_eq_left multiple]
      obtain ⟨q, qRun, qValue⟩ := UScalar.div_spec word (y := 10#u64) (by decide)
      obtain ⟨next, nextRun, nextValue⟩ := checked
        (UScalar.add_spec (x := removed) (y := 1#u32) (by
          rw [show (1#u32).val = 1 by rfl, UScalar.max_U32_eq]
          omega))
      rw [qRun, Std.bind_ok, nextRun, Std.bind_ok, WP.spec_ok]
      have divided : q.val * 10 = word.val := by
        rw [qValue, show (10#u64).val = 10 by rfl, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero multiple)]
      have qPositive : 0 < q.val := by omega
      have decrease : q.val < word.val := by omega
      refine ⟨⟨qPositive, ?_⟩, decrease⟩
      change q.val * 10 ^ next.val = n.val
      change next.val = removed.val + 1 at nextValue
      rw [nextValue, pow_succ', ← mul_assoc, divided, value]
    · rw [ite_eq_right multiple, WP.spec_ok]
      exact ⟨positive, multiple, value⟩
  · exact ⟨hn, by change n.val * 10 ^ 0 = n.val; simp⟩

theorem trim_correct (r d : Nat) (hr : 0 < r) (hsmall : r < d)
    (places : U32) (digits : U64) (chunk : places.val ≤ 19)
    (exactChunk : r * 10^places.val = digits.val * d) :
    ∃ z removed p, decimal_factors.strip_word_trailing_zeros digits = .ok (z, removed) ∧
      (places - removed : Result U32) = .ok p ∧
      0 < p.val ∧ p.val ≤ places.val ∧ z.val % 10 ≠ 0 ∧
      r * 10^p.val = z.val * d := by
  have positive : 0 < digits.val := by
    by_contra! zero
    have := Nat.mul_pos hr (Nat.pow_pos (n := places.val) (by decide : 0 < 10))
    rw [exactChunk, Nat.eq_zero_of_le_zero zero, Nat.zero_mul] at this
    exact Nat.lt_irrefl 0 this
  have small : digits.val < 10 ^ 19 := by
    have below : digits.val * d < 10 ^ places.val * d := by
      rw [← exactChunk, Nat.mul_comm (10 ^ places.val)]
      exact Nat.mul_lt_mul_of_pos_right hsmall (Nat.pow_pos (by decide))
    exact (Nat.lt_of_mul_lt_mul_right below).trans_le (Nat.pow_le_pow_right (by decide) chunk)
  obtain ⟨⟨z, removed⟩, run, stripped⟩ :=
    checked (strip_word_correct digits positive small)
  have value : z.val * 10 ^ removed.val = digits.val := stripped.2.2
  have fewer : removed.val < places.val := by
    by_contra! many
    have reduced : r = z.val * 10 ^ (removed.val - places.val) * d := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (n := places.val) (by decide : 0 < 10))
      rw [exactChunk, ← value]
      conv_lhs => rw [← Nat.sub_add_cancel many, pow_add]
      ring
    have least : d ≤ z.val * 10 ^ (removed.val - places.val) * d :=
      Nat.le_mul_of_pos_left d (Nat.mul_pos stripped.1 (Nat.pow_pos (by decide)))
    omega
  obtain ⟨p, sub, pv, _⟩ := checked (U32.sub_spec (x := places) (y := removed) fewer.le)
  refine ⟨z, removed, p, run, sub, by omega, by omega, stripped.2.1, ?_⟩
  apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (n := removed.val) (by decide : 0 < 10))
  rw [Nat.mul_assoc, ← pow_add, show p.val + removed.val = places.val by omega, exactChunk,
    ← value, Nat.mul_right_comm]

end Feelite.QuantumModelAppend
