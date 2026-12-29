import PowerPrefixMultiplyStore

namespace Feelite.PowerPrefixMultiply

open Aeneas Aeneas.Std Result ControlFlow
open PowerPrefixMultiplySpec
open feelite_decnum.rounded_power

abbrev Iter := core.ops.range.Range Usize

private theorem start_val (k last : Usize) :
    (core.num.Usize.saturating_sub k last).val = k.val - last.val := by
  change (max 0 (k.val - last.val)) % 2 ^ UScalarTy.Usize.numBits = k.val - last.val
  rw [Nat.zero_max, Nat.mod_eq_of_lt]
  exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.bv.isLt

theorem finish_step (a b xs : Digits) (p : Usize) (it : Iter) (carry : U64)
    (lost : Bool) (pos : Usize) (h : it.end.val ≤ it.start.val) :
    multiply_prefix_loop0.body a b p it xs carry lost pos =
      ok (done (xs, carry, lost, pos)) := by
  obtain ⟨⟨o, it'⟩, he, ho, _⟩ := result_ok
    (core.iter.range.IteratorRange.next_UScalar_none_spec
      (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
      (fun _ _ => rfl) it h)
  unfold multiply_prefix_loop0.body
  rw [he, bind_ok, ho]
  rfl

theorem diagonal_step {a b initial : Digits} (h : Inputs a b initial) (inner : Inner a b)
    (xs : Digits) (p : Usize) (it : Iter) (carry : U64) (lost : Bool) (k : Usize)
    (hp : p.val = initial.val.length) (hs : xs.val.length = p.val)
    (hk : it.start = k) (he : it.end.val = a.val.length + b.val.length - 1)
    (hlt : k.val < it.end.val) (hc : carry.val ≤ 9 * min a.val.length b.val.length) :
    ∃ (it' : Iter) (ys : Digits) (hi : U64) (next : Usize),
      multiply_prefix_loop0.body a b p it xs carry lost k =
        ok (cont (it', ys, hi, dropFlag p.val k.val lost xs, next)) ∧
      it'.start = next ∧ it'.end = it.end ∧ next.val = k.val + 1 ∧
      Written xs ys (k.val % p.val) ((carry.val + diagonal a b k.val) % 10) ∧
      hi.val = (carry.val + diagonal a b k.val) / 10 := by
  obtain ⟨⟨o, it'⟩, hir, ho, hstart, hend⟩ := result_ok
    (core.iter.range.IteratorRange.next_UScalar_some_spec
      (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
      (fun _ => rfl) (fun _ _ => rfl) it (hk.symm ▸ hlt))
  rw [hk] at ho hstart
  obtain ⟨lastB, hB, hB', _⟩ := result_ok
    (Usize.sub_spec (x := b.len) (y := 1#usize) (by simp; exact h.right.1))
  obtain ⟨lastA, hA, hA', _⟩ := result_ok
    (Usize.sub_spec (x := a.len) (y := 1#usize) (by simp; exact h.left.1))
  let start := core.num.Usize.saturating_sub k lastB
  let stop := core.cmp.impls.OrdUsize.min k lastA
  have hv₁ : start.val = k.val - (b.val.length - 1) := by
    rw [start_val, hB']
    simp
  have hv₂ : stop.val = min k.val (a.val.length - 1) := by
    rw [core.cmp.impls.OrdUsize.min_val, hA']
    simp
  obtain ⟨sum, hsum, hv⟩ := inner k start stop carry (he ▸ hlt) hv₁ hv₂ hc
  have hw := h.position
  obtain ⟨idx, d, ys, hi, next, hf, hd, hm, hy, hi', hn, hwritten, hvhi, hn'⟩ :=
    store p k xs lost sum (hp.symm ▸ h.space) hs (by omega)
  rw [hv] at hwritten hvhi
  refine ⟨it', ys, hi, next, ?_, (UScalar.eq_equiv _ _).2 (hstart.trans hn'.symm),
    hend, hn', hwritten, hvhi⟩
  unfold multiply_prefix_loop0.body
  subst o
  rw [hir, bind_ok]
  simp only [uncurry_apply_pair, hB, bind_ok, lift, hA, core.ops.range.RangeInclusive.new]
  rw [hsum, bind_ok, hf, bind_ok, hd, bind_ok, hm, bind_ok, hy, bind_ok,
    hi', bind_ok, hn, bind_ok]

end Feelite.PowerPrefixMultiply
