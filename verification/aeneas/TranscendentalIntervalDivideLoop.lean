import DivisionLimbQuotient
import SignedSumAccumulatorOrder
import SignedSumAccumulatorLex
import TranscendentalIntervalKernelSpec

set_option maxHeartbeats 1600000

namespace Feelite.TranscendentalIntervalDivide

open Aeneas Aeneas.Std Result ControlFlow
open DivisionCorePremises (wordsValue wordsValue_lt radix bitWidth)
open DivisionProof (checked slice_array_val quotient_set_bit words_nil words_replicate_zero Trimmed val_and_one)
open TranscendentalIntervalKernelSpec (V Combine)
open feelite_decnum
open private next_rev_range RevRange rangeStep bitWidth_bounds word_prefix_step from DivisionLimbQuotient
open private doubleWord doubleWord_correct walk_correct Iter from DivisionCarry
open private compare_equal_width_correct from SignedSumAccumulatorOrder

def IntegerWords (f : Slice U64 → Result Usize) : Prop :=
  ∀ s, ∃ count, f s = .ok count ∧ Trimmed s.val count.val

private theorem slice_width {n : Usize} (a : Array U64 n) :
    a.to_slice.val.length = n.val :=
  by rw [slice_array_val, a.property]

private theorem value_bound {n : Usize} (a : Array U64 n) : V a < radix ^ n.val := by
  simpa only [V, a.property] using wordsValue_lt a.val

private theorem shift_remainder_correct {rem : Usize} (a : Array U64 rem) (incoming : U64)
    (hi : incoming.val ≤ 1) :
    ∃ carry tail back,
      fixed_division.restoring_limb_div_rem_loop0_loop0_loop0 ⟨a.to_slice, 0⟩ id incoming =
        .ok (carry, tail, back) ∧
      carry.val ≤ 1 ∧ (back tail).slice.val.length = rem.val ∧
      wordsValue (back tail).slice.val + carry.val * radix ^ rem.val =
        V a * 2 + incoming.val := by
  let s := a.to_slice
  have w := walk_correct s incoming 2 (fun c => c.val ≤ 1) hi doubleWord doubleWord_correct
    (fun carry it back => (carry, it, back))
    (fun (carry, it, back) => carry.val ≤ 1 ∧ (back it).slice.val.length = s.val.length ∧
      wordsValue (back it).slice.val + carry.val * radix ^ s.val.length =
        wordsValue s.val * 2 + incoming.val)
    (fun _ _ _ hc hl hv => ⟨hc, hl, hv⟩)
  have hb : (fun ((it, back, carry) : Iter × (Iter → Iter) × U64) => do
        let (o, next, update) ← core.slice.iter.IteratorIterMut.next it
        match o with
        | none => .ok (.done (carry, next, fun t => back (update t none)))
        | some word =>
          let (low, high) ← doubleWord word carry
          .ok (.cont (next, fun t => back (update t (some low)), high))) =
      (fun (it, back, carry) =>
        fixed_division.restoring_limb_div_rem_loop0_loop0_loop0.body it back carry) := by
    funext state
    rcases state with ⟨it, back, carry⟩
    dsimp only
    unfold fixed_division.restoring_limb_div_rem_loop0_loop0_loop0.body
    congr 1
    funext x
    obtain ⟨o, next, update⟩ := x
    cases o <;> simp [doubleWord, Std.lift]
  have w' : fixed_division.restoring_limb_div_rem_loop0_loop0_loop0 ⟨s, 0⟩ id incoming
      ⦃ (carry, it, back) => carry.val ≤ 1 ∧ (back it).slice.val.length = s.val.length ∧
        wordsValue (back it).slice.val + carry.val * radix ^ s.val.length =
          wordsValue s.val * 2 + incoming.val ⦄ := by
    unfold fixed_division.restoring_limb_div_rem_loop0_loop0_loop0
    rw [← hb]
    exact w
  obtain ⟨⟨carry, tail, back⟩, h, hc, hl, hv⟩ := checked w'
  have hs : s.val.length = rem.val := slice_width a
  rw [hs, show s.val = a.val from slice_array_val a] at hv
  exact ⟨carry, tail, back, h, hc, hl.trans hs, hv⟩

private theorem wrapping_sub_from_decomposition {rem : Usize}
    (combine : Combine radix_carry.combine_equal_width.byOp) (low divisor : Array U64 rem)
    (high value : Nat) (h : V low + high * radix ^ rem.val = value)
    (hge : V divisor ≤ value)
    (hlt : value - V divisor < radix ^ rem.val) :
    ∃ borrow s, radix_carry.combine_equal_width.byOp low.to_slice divisor.to_slice .Subtract = .ok (borrow, s) ∧
      V (Array.from_slice low s) = value - V divisor := by
  obtain ⟨borrow, s, hrun, hlen, heq⟩ :=
    (combine low.to_slice divisor.to_slice ((slice_width low).trans (slice_width divisor).symm)).2
  refine ⟨borrow, s, hrun, ?_⟩
  rw [V, Array.from_slice_val _ _ (hlen.trans (slice_width low))]
  have hb : wordsValue s.val + V divisor = V low + (if borrow then radix ^ rem.val else 0) := by
    rw [slice_width, slice_array_val, slice_array_val] at heq
    exact heq
  clear heq
  have hs : wordsValue s.val < radix ^ rem.val := by
    simpa only [hlen, slice_width] using wordsValue_lt s.val
  have hLow := value_bound low
  have hD := value_bound divisor
  cases borrow <;> simp only [Bool.false_eq_true, ite_false, ite_true, Nat.add_zero] at hb
  · have hh : high = 0 := by
      by_contra hn
      have := Nat.le_mul_of_pos_left (radix ^ rem.val) (Nat.pos_of_ne_zero hn)
      omega
    rw [hh, zero_mul, add_zero] at h
    omega
  · have hh : high = 1 := by
      by_contra hn
      rcases Nat.eq_zero_or_pos high with hz | hz
      · rw [hz, zero_mul, add_zero] at h
        omega
      · have := Nat.mul_le_mul_right (radix ^ rem.val) (show 2 ≤ high by omega)
        omega
    rw [hh, one_mul] at h
    omega

private theorem subtract_when_ge {w rem : Usize} {β : Type}
    (combine : Combine radix_carry.combine_equal_width.byOp) (q : Array U64 w)
    (r d : Array U64 rem) (i : Usize) (bit : U32) (hi : i.val < q.length) (hb : bit.val < 64)
    (hzero : (q.val[i.val]!).val % 2 ^ (bit.val + 1) = 0)
    (high value : Nat) (h : V r + high * (radix ^ rem.val) = value)
    (hge : V d ≤ value) (hlt : value < 2 * V d)
    (finish : Array U64 w → Array U64 rem → Result β) :
    ∃ q' r', (do
      let (s, back) ← lift (Array.to_slice_mut r)
      let ds ← lift (Array.to_slice d)
      let (_, lo) ← radix_carry.combine_equal_width.byOp s ds .Subtract
      let mask ← 1#u64 <<< bit
      let word ← Array.index_usize q i
      let q' ← Array.update q i (word ||| mask)
      finish q' (back lo)) = finish q' r' ∧
      V r' = value - V d ∧
      wordsValue q'.val = wordsValue q.val + 2 ^ bit.val * radix ^ i.val ∧
      (q'.val[i.val]!).val % 2 ^ bit.val = 0 ∧
      (∀ j : Nat, j < i.val → q'.val[j]! = q.val[j]!) := by
  have hlt' : value - V d < (radix ^ rem.val) := by
    have := value_bound d
    omega
  obtain ⟨borrow, lo, hrun, hvalue⟩ :=
    wrapping_sub_from_decomposition combine r d high value h hge hlt'
  obtain ⟨q', hq, hqv, hqzero, hkeep⟩ := quotient_set_bit q i bit hi hb hzero
  refine ⟨q', Array.from_slice r lo, ?_, hvalue, hqv, hqzero, hkeep⟩
  simp only [Array.to_slice_mut, Std.lift, Std.bind_ok]
  change Std.bind (radix_carry.combine_equal_width.byOp r.to_slice d.to_slice .Subtract) _ = _
  rw [hrun, Std.bind_ok]
  change (do
    let mask ← 1#u64 <<< bit
    let word ← Array.index_usize q i
    let out ← Array.update q i (word ||| mask)
    finish out (Array.from_slice r lo)) = _
  have chain := congrArg (fun m : Result (Array U64 w) => Std.bind m (fun out =>
    finish out (Array.from_slice r lo))) hq
  simpa only [Std.bind_tc_eq, Std.bind_assoc, Std.bind_ok] using chain

private theorem remainder_bit {w rem : Usize} (comparison : SignedSumAccumulatorSpec.Comparison)
    (combine : Combine radix_carry.combine_equal_width.byOp) (n q : Array U64 w)
    (d r : Array U64 rem) (i : Usize) (before after : RevRange U32) (bit : U32)
    (hnext : core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (rangeStep core.clone.CloneU32 core.cmp.PartialOrdU32) before = .ok (some bit, after))
    (hi : i.val < n.length) (hb : bit.val < 64) (hr : V r < V d)
    (hzero : (q.val[i.val]!).val % 2 ^ (bit.val + 1) = 0) :
    ∃ q' r', fixed_division.restoring_limb_div_rem_loop0_loop0.body n d i before q r =
      .ok (.cont (after, q', r')) ∧
      let x := V r * 2 + (n.val[i.val]'hi).val / 2^bit.val % 2
      V r' < V d ∧
      wordsValue q'.val * V d + V r' * (2 ^ bit.val * radix ^ i.val) =
        wordsValue q.val * V d + x * (2 ^ bit.val * radix ^ i.val) ∧
      (q'.val[i.val]!).val % 2 ^ bit.val = 0 ∧
      (∀ j : Nat, j < i.val → q'.val[j]! = q.val[j]!) := by
  unfold fixed_division.restoring_limb_div_rem_loop0_loop0.body
  rw [hnext, Std.bind_ok]
  change ∃ q' r', Std.bind (Array.index_usize n i) _ = ok (cont (after, q', r')) ∧ _
  let it := after
  obtain ⟨word, hw, hwv⟩ := checked (Array.index_usize_spec n i hi)
  obtain ⟨shifted, hs, hshift, _⟩ := checked (U64.ShiftRight_spec word bit hb)
  let input := shifted &&& 1#u64
  have hini : input.val ≤ 1 := by rw [val_and_one]; omega
  have hbval : input.val = (n.val[i.val]'(hi)).val / 2^bit.val % 2 := by
    rw [val_and_one, hshift, Nat.shiftRight_eq_div_pow, hwv]
  obtain ⟨carry, tail, back, hrun, hcarry, hlen, hv⟩ := shift_remainder_correct r input hini
  let low := Array.from_slice r (back tail).slice
  let value := V r * 2 + input.val
  have hv' : V low + carry.val * (radix ^ rem.val) = value := by
    rw [V, Array.from_slice_val _ _ hlen]
    exact hv
  have hlt : value < 2 * V d := by dsimp only [value]; omega
  have hq : i.val < q.length := by
    change i.val < q.val.length
    rw [q.property, ← n.property]
    exact hi
  rw [← hbval]
  simp only [hw, hs, Std.bind_ok, Std.lift,
    MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter]
  change ∃ q' r', Std.bind
    (fixed_division.restoring_limb_div_rem_loop0_loop0_loop0 ⟨r.to_slice, 0⟩ id input)
    _ = ok (cont (it, q', r')) ∧ _
  rw [hrun, Std.bind_ok]
  let sub : Result (ControlFlow (RevRange U32 × Array U64 w × (Array U64 rem))
      (Array U64 w × (Array U64 rem))) := do
    let (s, to_slice_back) := Array.to_slice_mut low
    let (_, lo) ← radix_carry.combine_equal_width.byOp s d.to_slice .Subtract
    let mask ← 1#u64 <<< bit
    let word ← Array.index_usize q i
    let q' ← Array.update q i (word ||| mask)
    ok (cont (it, q', to_slice_back lo))
  change ∃ q' r', (if carry != 0#u64 then sub else do
    let cmp ← payload.compare_equal_width core.cmp.OrdU64 low.to_slice d.to_slice
    let b ←
      match cmp with
      | Ordering.lt => ok true
      | Ordering.eq => ok false
      | Ordering.gt => ok false
    if b then ok (cont (it, q, low)) else sub) = ok (cont (it, q', r')) ∧
    V r' < V d ∧
    wordsValue q'.val * V d + V r' * (2 ^ bit.val * radix ^ i.val) =
      wordsValue q.val * V d + value * (2 ^ bit.val * radix ^ i.val) ∧
    (q'.val[i.val]!).val % 2 ^ bit.val = 0 ∧
    (∀ j : Nat, j < i.val → q'.val[j]! = q.val[j]!)
  have conclude_sub (hge : V d ≤ value) :
      ∃ q' r', sub = ok (cont (it, q', r')) ∧
        V r' < V d ∧
        wordsValue q'.val * V d + V r' * (2 ^ bit.val * radix ^ i.val) =
          wordsValue q.val * V d + value * (2 ^ bit.val * radix ^ i.val) ∧
        (q'.val[i.val]!).val % 2 ^ bit.val = 0 ∧
        (∀ j : Nat, j < i.val → q'.val[j]! = q.val[j]!) := by
    obtain ⟨out, rem, hrun', hrem, hquot, hz', hkeep⟩ :=
      subtract_when_ge combine q low d i bit hq hb hzero carry.val value hv' hge hlt
        (fun q r => ok (cont (it, q, r)))
    refine ⟨out, rem, ?_, by omega, ?_, hz', hkeep⟩
    · simpa only [sub, Std.lift, Std.bind_ok] using hrun'
    · let weight := 2 ^ bit.val * radix ^ i.val
      calc
        _ = wordsValue q.val * V d +
            (V d + V rem) * weight := by rw [hquot]; dsimp [weight]; ring
        _ = _ := by rw [hrem, Nat.add_sub_of_le hge]
  by_cases hz : carry = 0#u64
  · have hzv : carry.val = 0 := by rw [hz]; rfl
    have hbz : ¬(carry != 0#u64) = true := by simp [hz]
    rw [ite_eq_right hbz]
    rw [compare_equal_width_correct comparison SignedSumAccumulator.lexical _ _
      ((slice_width low).trans (slice_width d).symm), Std.bind_ok]
    have hvzero : V low = value := by simpa [hzv] using hv'
    by_cases hc : value < V d
    · have he : compare (wordsValue low.to_slice.val) (wordsValue d.to_slice.val) = .lt := by
        apply Nat.compare_eq_lt.mpr
        rw [slice_array_val, slice_array_val]
        change V low < V d
        rwa [hvzero]
      simp only [he, Std.bind_ok, ite_true]
      refine ⟨q, low, rfl, hvzero ▸ hc, by rw [hvzero], ?_, fun _ _ => rfl⟩
      exact Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 2 (Nat.le_succ _)).trans
        (Nat.dvd_of_mod_eq_zero hzero))
    · have he : compare (wordsValue low.to_slice.val) (wordsValue d.to_slice.val) ≠ .lt := by
        intro hh
        apply hc
        have hlt' := Nat.compare_eq_lt.mp hh
        rw [slice_array_val, slice_array_val] at hlt'
        change V low < V d at hlt'
        rwa [hvzero] at hlt'
      generalize hr' : compare (wordsValue low.to_slice.val) (wordsValue d.to_slice.val) = cmp at he ⊢
      cases cmp with
      | lt => exact (he rfl).elim
      | eq | gt =>
        simpa only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] using conclude_sub (by omega)
  · have hzv : carry.val = 1 := by
      have hne : carry.val ≠ 0 := fun h => hz ((UScalar.eq_equiv ..).mpr h)
      omega
    have hbz : (carry != 0#u64) = true := by simpa only [bne_iff_ne] using hz
    have hge : V d ≤ value := by
      have hvd := value_bound d
      rw [hzv, Nat.one_mul] at hv'
      omega
    simpa only [hbz, ite_true] using conclude_sub hge

private theorem bit_loop_correct {w rem : Usize} (comparison : SignedSumAccumulatorSpec.Comparison)
    (combine : Combine radix_carry.combine_equal_width.byOp) (n q : Array U64 w)
    (d r : Array U64 rem) (i : Usize) (width : U32)
    (hi : i.val < n.length) (hw : width.val ≤ 64) (hr : V r < V d)
    (hq : (q.val[i.val]!).val % 2 ^ width.val = 0) :
    fixed_division.restoring_limb_div_rem_loop0_loop0 ⟨⟨0#u32, width⟩⟩ n d q r i
      ⦃ out => V out.2 < V d ∧
        wordsValue out.1.val * V d + V out.2 * radix ^ i.val =
          wordsValue q.val * V d +
            (V r * 2 ^ width.val + (n.val[i.val]'hi).val % 2 ^ width.val) *
              radix ^ i.val ∧
        ∀ j : Nat, j < i.val → out.1.val[j]! = q.val[j]! ⦄ := by
  let word := (n.val[i.val]'hi).val
  let m := V d
  let weight := radix ^ i.val
  let balance (out : Array U64 w × (Array U64 rem)) (k : Nat) :=
    wordsValue out.1.val * m + (V out.2 * 2 ^ k + word % 2 ^ k) * weight
  let target := balance (q, r) width.val
  let inv (s : RevRange U32 × Array U64 w × (Array U64 rem)) : Prop :=
    s.1.iter.start.val = 0 ∧ s.1.iter.end.val ≤ 64 ∧ V s.2.2 < m ∧
    (s.2.1.val[i.val]!).val % 2 ^ s.1.iter.end.val = 0 ∧
    balance s.2 s.1.iter.end.val = target ∧ (∀ j : Nat, j < i.val → s.2.1.val[j]! = q.val[j]!)
  unfold fixed_division.restoring_limb_div_rem_loop0_loop0
  refine @loop.spec_decr_nat (RevRange U32 × Array U64 w × (Array U64 rem))
    (Array U64 w × (Array U64 rem)) (fun s => s.1.iter.end.val) inv _
    (fun (it, q, r) => fixed_division.restoring_limb_div_rem_loop0_loop0.body n d i it q r)
    _ ?_ ?_
  · rintro ⟨it, q', r'⟩ ⟨hstart, hwidth, hrem, hdiv, heq, hkeep⟩
    dsimp only at hstart hwidth hrem hdiv heq hkeep
    change (fixed_division.restoring_limb_div_rem_loop0_loop0.body n d i it q' r') ⦃ _ ⦄
    obtain ⟨o, it', hnext, hshape⟩ := next_rev_range
      core.clone.CloneU32 core.cmp.PartialOrdU32 (fun _ _ => rfl) it
    by_cases h : it.iter.start.val < it.iter.end.val
    · rw [ite_eq_left h] at hshape
      obtain ⟨ho, hend, hstart'⟩ := hshape
      let bit := it'.iter.end
      have hb : bit.val < 64 := by change it'.iter.end.val < 64; omega
      have hdiv' : (q'.val[i.val]!).val % 2 ^ (bit.val + 1) = 0 := by
        change _ % 2 ^ (it'.iter.end.val + 1) = 0
        rwa [hend]
      obtain ⟨q'', r'', hrun, hsmall, harr, hzero, hslots⟩ :=
        remainder_bit comparison combine n q' d r' i it it' bit (ho ▸ hnext) hi hb hrem hdiv'
      rw [hrun, WP.spec_ok]
      change inv (it', q'', r'') ∧ it'.iter.end.val < it.iter.end.val
      refine ⟨⟨by change it'.iter.start.val = 0; rwa [hstart'], Nat.le_of_lt hb, hsmall, hzero, ?_, ?_⟩, by omega⟩
      · change balance (q'', r'') bit.val = target
        rw [← heq, ← hend]
        dsimp [balance]
        rw [Nat.mod_pow_succ, pow_succ]
        change wordsValue q''.val * m + V r'' * (2 ^ bit.val * weight) =
          wordsValue q'.val * m + (V r' * 2 + word / 2 ^ bit.val % 2) *
            (2 ^ bit.val * weight) at harr
        calc
          _ = (wordsValue q''.val * m + V r'' * (2 ^ bit.val * weight)) +
                (word % 2 ^ bit.val) * weight := by ring
          _ = _ := by
            rw [harr]
            change _ = wordsValue q'.val * m +
              (V r' * (2 ^ bit.val * 2) +
                (word % 2 ^ bit.val + 2 ^ bit.val * (word / 2 ^ bit.val % 2))) * weight
            ring
      · intro j hj
        exact (hslots j hj).trans (hkeep j hj)
    · rw [ite_eq_right h] at hshape
      unfold fixed_division.restoring_limb_div_rem_loop0_loop0.body
      rw [hnext, Std.bind_ok, hshape.1]
      change (.ok (.done (q', r')) : Result (ControlFlow
        (RevRange U32 × Array U64 w × (Array U64 rem)) (Array U64 w × (Array U64 rem)))) ⦃ _ ⦄
      rw [WP.spec_ok]
      have hz : it.iter.end.val = 0 := by omega
      rw [hz] at heq
      refine ⟨hrem, ?_, hkeep⟩
      simpa [balance, target, m, word, weight, Nat.mod_one] using heq
  · exact ⟨rfl, hw, hr, hq, rfl, fun _ _ => rfl⟩

private theorem word_loop_correct {w rem : Usize} (comparison : SignedSumAccumulatorSpec.Comparison)
    (combine : Combine radix_carry.combine_equal_width.byOp) (n : Array U64 w) (d : Array U64 rem)
    (hd : 0 < V d) (count : Usize) (trim : Trimmed n.val count.val) :
    fixed_division.restoring_limb_div_rem_loop0 ⟨⟨0#usize, count⟩⟩ n d
        (Array.repeat w 0#u64) (Array.repeat rem 0#u64) count
      ⦃ out => V out.2 < V d ∧
        wordsValue n.val = wordsValue out.1.val * V d + V out.2 ⦄ := by
  let m := V d
  let target := wordsValue n.val
  let inv (s : RevRange Usize × Array U64 w × (Array U64 rem)) : Prop :=
    s.1.iter.start.val = 0 ∧ s.1.iter.end.val ≤ count.val ∧ V s.2.2 < m ∧
    (s.1.iter.end.val = count.val → V s.2.2 = 0) ∧
    (∀ j : Nat, j < s.1.iter.end.val → s.2.1.val[j]! = 0#u64) ∧
    wordsValue s.2.1.val * m + V s.2.2 * radix^s.1.iter.end.val +
      wordsValue (n.val.take s.1.iter.end.val) = target
  unfold fixed_division.restoring_limb_div_rem_loop0
  refine @loop.spec_decr_nat (RevRange Usize × Array U64 w × (Array U64 rem))
    (Array U64 w × (Array U64 rem)) (fun s => s.1.iter.end.val) inv
    (fun out => V out.2 < m ∧ target = wordsValue out.1.val * m + V out.2)
    (fun (it, q, r) => fixed_division.restoring_limb_div_rem_loop0.body n d count it q r)
    _ ?_ ?_
  · rintro ⟨it, q, r⟩ ⟨hs, hc, hr, hfirst, hz, heq⟩
    dsimp only at hs hc hr hfirst hz heq
    unfold fixed_division.restoring_limb_div_rem_loop0.body
    obtain ⟨o, it', hnext, hshape⟩ := next_rev_range
      core.clone.CloneUsize core.cmp.PartialOrdUsize (fun _ _ => rfl) it
    change (Std.bind _ _) ⦃ _ ⦄
    rw [hnext, Std.bind_ok]
    by_cases h : it.iter.start.val < it.iter.end.val
    · rw [ite_eq_left h] at hshape
      obtain ⟨ho, hend, hstart'⟩ := hshape
      rw [ho]
      let i := it'.iter.end
      have hib : i.val < n.length := by
        have ht := trim.1
        change i.val < n.val.length
        change i.val + 1 = it.iter.end.val at hend
        omega
      have hadd : i.val + 1 ≤ Usize.max := by
        have hbound := count.hBounds
        scalar_tac
      change (Std.bind (i + 1#usize) _) ⦃ _ ⦄
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) hadd)
      intro next hnextv
      have hn : next.val = it.iter.end.val := hnextv.trans hend
      have hwidth :
          (if next = count then do
            let word ← Array.index_usize n i
            let zeros ← lift (core.num.U64.leading_zeros word)
            core.num.U64.BITS - zeros
          else ok 64#u32) ⦃ width =>
            width.val ≤ 64 ∧
            V r * 2^width.val + (n.val[i.val]'(hib)).val % 2^width.val =
              V r * radix + (n.val[i.val]'(hib)).val ⦄ := by
        by_cases he : next = count
        · rw [ite_eq_left he]
          apply WP.spec_bind (Array.index_usize_spec n i hib)
          intro word hw
          simp only [Std.lift, Std.bind_ok]
          apply WP.spec_mono (ScalarRewrites.bits_sub_leading_zeros word)
          intro width hv
          change width.val = bitWidth word.val at hv
          have hR := hfirst (by rw [← hn, he])
          have hb := bitWidth_bounds word
          refine ⟨hv ▸ hb.1, ?_⟩
          rw [hR, Nat.zero_mul, Nat.zero_add, Nat.zero_mul, Nat.zero_add, ← hw, hv,
            Nat.mod_eq_of_lt hb.2]
        · rw [ite_eq_right he, WP.spec_ok]
          have hword := U64.lt_succ_max (n.val[i.val]'(hib))
          change (n.val[i.val]'(hib)).val < radix at hword
          change 64 ≤ 64 ∧ V r * radix + _ % radix = _
          rw [Nat.mod_eq_of_lt hword]
          exact ⟨Nat.le_refl _, rfl⟩
      apply WP.spec_bind hwidth
      rintro width ⟨hw, heqWidth⟩
      simp only [core.iter.traits.iterator.Iterator.rev.trait_default,
        core.iter.traits.iterator.Iterator.rev.default, Std.bind_ok]
      have hq : (q.val[i.val]!).val % 2 ^ width.val = 0 := by
        rw [hz _ (by change it'.iter.end.val < it.iter.end.val; omega)]
        exact Nat.zero_mod _
      apply WP.spec_bind (bit_loop_correct comparison combine n q d r i width hib hw hr hq)
      rintro ⟨q', r'⟩ ⟨hsmall, hR, hkeep⟩
      dsimp only at hsmall hR hkeep
      rw [heqWidth] at hR
      change (ok (cont (it', q', r')) :
        Result (ControlFlow (RevRange Usize × Array U64 w × (Array U64 rem))
          (Array U64 w × (Array U64 rem)))) ⦃ _ ⦄
      rw [WP.spec_ok]
      change inv (it', q', r') ∧ i.val < it.iter.end.val
      change i.val + 1 = it.iter.end.val at hend
      have ile : i.val ≤ count.val := by omega
      have ilt : i.val < count.val := by omega
      refine ⟨⟨by change it'.iter.start.val = 0; rwa [hstart'], ile, hsmall, ?_, ?_, ?_⟩, by omega⟩
      · intro eq
        exact False.elim (ilt.ne eq)
      · intro j hj
        change j < i.val at hj
        exact (hkeep j hj).trans (hz j (by omega))
      · change wordsValue q'.val * m + V r' * radix ^ i.val +
          wordsValue (n.val.take i.val) = target
        rw [hR, ← heq, ← hend, word_prefix_step hib, pow_succ]
        ring
    · rw [ite_eq_right h] at hshape
      rw [hshape.1]
      change (.ok (.done (q, r)) : Result (ControlFlow
        (RevRange Usize × Array U64 w × (Array U64 rem)) (Array U64 w × (Array U64 rem)))) ⦃ _ ⦄
      rw [WP.spec_ok]
      have hz : it.iter.end.val = 0 := by omega
      rw [hz, pow_zero, List.take_zero, words_nil, Nat.mul_one, Nat.add_zero] at heq
      exact ⟨hr, heq.symm⟩
  · change 0 = 0 ∧ count.val ≤ count.val ∧ V (Array.repeat rem 0#u64) < m ∧ _
    have hzero : V (Array.repeat rem 0#u64) = 0 := by
      simp [V]
    refine ⟨rfl, le_rfl, by simpa [hzero, m] using hd, fun _ => hzero, ?_, ?_⟩
    · intro j hj
      rw [Array.repeat_val, getElem!_pos]
      · exact List.getElem_replicate _
      · have hn := n.property
        simpa using hj.trans_le (trim.1.trans_eq hn)
    · simp [hzero, target, trim.value]

theorem restoring_correct {words rem : Usize}
    (countWords : IntegerWords payload.integer_words)
    (comparison : SignedSumAccumulatorSpec.Comparison) (combine : Combine radix_carry.combine_equal_width.byOp)
    (n : Array U64 words) (d : Array U64 rem) (hd : 0 < V d) :
    ∃ q r, fixed_division.restoring_limb_div_rem n d = .ok (q, r) ∧
      V n = V q * V d + V r ∧ V r < V d := by
  obtain ⟨count, hc, ht⟩ := countWords n.to_slice
  rw [slice_array_val] at ht
  unfold fixed_division.restoring_limb_div_rem
  simp only [Std.lift, Std.bind_ok, hc, core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default]
  obtain ⟨⟨q, r⟩, h, hr, hn⟩ := checked (word_loop_correct comparison combine n d hd count ht)
  exact ⟨q, r, h, hn, hr⟩

#print axioms restoring_correct

end Feelite.TranscendentalIntervalDivide
