import FixedLimbDivision
import ScalarRewrites
import DecimalModuloCarry
import DecimalModuloWordOperations

set_option maxHeartbeats 1600000

namespace Feelite.DecimalModuloProof
open Aeneas Aeneas.Std Result ControlFlow
open DecimalModuloSpec DecimalModuloPremises
open feelite_decnum

private abbrev RevRange (α : Type) := core.iter.adapters.rev.Rev (core.ops.range.Range α)
private abbrev rangeStep {ty : UScalarTy} (clone : core.clone.Clone (UScalar ty))
    (ord : core.cmp.PartialOrd (UScalar ty) (UScalar ty)) :=
  core.ops.range.Range.Insts.DoubleEndedIterator (core.iter.range.UScalarStep ty clone ord)

private theorem next_rev_range {ty : UScalarTy} (clone : core.clone.Clone (UScalar ty))
    (ord : core.cmp.PartialOrd (UScalar ty) (UScalar ty))
    (lt : ∀ a b, ord.lt a b = .ok (decide (a.val < b.val)))
    (it : RevRange (UScalar ty)) :
    ∃ o it', core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (rangeStep clone ord) it = .ok (o, it') ∧
      if it.iter.start.val < it.iter.end.val then
        o = some it'.iter.end ∧ it'.iter.end.val + 1 = it.iter.end.val ∧
        it'.iter.start = it.iter.start
      else o = none ∧ it' = it := by
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  dsimp only [rangeStep, core.ops.range.Range.Insts.DoubleEndedIterator,
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back, core.iter.range.UScalarStep]
  rw [lt, Std.bind_ok]
  by_cases h : it.iter.start.val < it.iter.end.val
  · have hp : (1#usize).val ≤ it.iter.end.val := by
      change 1 ≤ it.iter.end.val
      omega
    let prev : UScalar ty := UScalar.ofNatCore (it.iter.end.val - (1#usize).val)
      (by have hb := it.iter.end.hBounds; omega)
    let prior : RevRange (UScalar ty) := ⟨{ it.iter with «end» := prev }⟩
    have he : core.iter.range.UScalarStep.backward_checked it.iter.end 1#usize = ok (some prev) := by
      unfold core.iter.range.UScalarStep.backward_checked
      rw [dite_eq_left hp]
    simp only [h, decide_true, ite_true, he, Std.bind_ok]
    refine ⟨some prev, prior, rfl, rfl, ?_, rfl⟩
    have hprev : prev.val = it.iter.end.val - 1 := UScalar.ofNatCore_val_eq ..
    change prev.val + 1 = it.iter.end.val
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
    exact ⟨none, it, rfl, rfl, rfl⟩

private theorem subtract_when_ge {w : Usize} {β : Type} (c : Contracts) (q : Array U64 w)
    (r d : Uint256) (i : Usize) (bit : U32) (hi : i.val < q.length) (hb : bit.val < 64)
    (high value : Nat) (h : coefficientValue r + high * capacity = value)
    (hge : coefficientValue d ≤ value) (hlt : value < 2 * coefficientValue d)
    (finish : Array U64 w → Uint256 → Result β) :
    ∃ q' r', (do
      let (s, back) ← lift (Array.to_slice_mut r)
      let ds ← lift (Array.to_slice d)
      let (_, lo) ← radix_carry.combine_equal_width s ds true
      let mask ← 1#u64 <<< bit
      let word ← Array.index_usize q i
      let q' ← Array.update q i (word ||| mask)
      finish q' (back lo)) = finish q' r' ∧
      coefficientValue r' = value % coefficientValue d := by
  obtain ⟨b, lo, hrun, hlen, hv, _⟩ :=
    c.combineHolds r.to_slice d.to_slice (uint256_slice_length r) (uint256_slice_length d)
  obtain ⟨mask, hmask, _⟩ := checked (U64.ShiftLeft_spec 1#u64 bit hb)
  obtain ⟨word, hw, _⟩ := checked (Array.index_usize_spec q i hi)
  obtain ⟨q', hq, _⟩ := checked (Array.update_spec q i (word ||| mask) hi)
  let r' := Array.from_slice r lo
  have hrun' : Uint256.wrapping_sub r d = .ok r' := by
    unfold Uint256.wrapping_sub radix_carry.combine
    simp only [Array.to_slice_mut, Std.lift, Std.bind_ok]
    change Std.bind (Std.bind (radix_carry.combine_equal_width r.to_slice d.to_slice true)
      (fun (b, lo) => .ok (Array.from_slice r lo, b))) (fun z => .ok z.1) = _
    rw [hrun, Std.bind_ok, Std.bind_ok]
  obtain ⟨out, hout, hvalue⟩ := wrapping_sub_from_decomposition c r d high value h hge
    (by have := coefficient_bound d; omega)
  have he : out = r' := Result.ok_injective (hout.symm.trans hrun')
  subst out
  refine ⟨q', r', ?_, ?_⟩
  · simp only [Array.to_slice_mut, Std.lift, Std.bind_ok]
    change Std.bind (radix_carry.combine_equal_width r.to_slice d.to_slice true)
      (fun (_, lo) => do
        let mask ← 1#u64 <<< bit
        let word ← Array.index_usize q i
        let q' ← Array.update q i (word ||| mask)
        finish q' (Array.from_slice r lo)) = _
    rw [hrun, Std.bind_ok]
    change (do
      let m ← 1#u64 <<< bit
      let w ← Array.index_usize q i
      let u ← Array.update q i (w ||| m)
      finish u r') = _
    simp only [Std.bind_tc_eq, hmask, Std.bind_ok, hw, hq]
  · rw [hvalue, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]

private theorem remainder_bit {w : Usize} (c : Contracts) (n q : Array U64 w)
    (d r : Uint256) (i : Usize) (before after : RevRange U32) (bit : U32)
    (hnext : core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (rangeStep core.clone.CloneU32 core.cmp.PartialOrdU32) before = .ok (some bit, after))
    (hi : i.val < n.length) (hb : bit.val < 64) (hr : coefficientValue r < coefficientValue d) :
    ∃ q' r', fixed_division.restoring_limb_div_rem_loop0_loop0.body n d i before q r =
      .ok (.cont (after, q', r')) ∧
      coefficientValue r' =
        (coefficientValue r * 2 + (n.val[i.val]'(hi)).val / 2^bit.val % 2) % coefficientValue d := by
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
  let value := coefficientValue r * 2 + input.val
  have hv' : coefficientValue low + carry.val * capacity = value := by
    rw [coefficient_words, Array.from_slice_val _ _ hlen]
    exact hv
  have hlt : value < 2 * coefficientValue d := by dsimp only [value]; omega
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
  let sub : Result (ControlFlow (RevRange U32 × Array U64 w × Uint256)
      (Array U64 w × Uint256)) := do
    let (s, to_slice_back) := Array.to_slice_mut low
    let (_, lo) ← radix_carry.combine_equal_width s d.to_slice true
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
    coefficientValue r' = value % coefficientValue d
  have conclude_sub (hge : coefficientValue d ≤ value) :
      ∃ q' r', sub = ok (cont (it, q', r')) ∧
        coefficientValue r' = value % coefficientValue d := by
    simpa only [sub, Std.lift, Std.bind_ok] using
      subtract_when_ge c q low d i bit hq hb carry.val value hv' hge hlt
        (fun q r => ok (cont (it, q, r)))
  by_cases hz : carry = 0#u64
  · have hzv : carry.val = 0 := by rw [hz]; rfl
    have hbz : ¬(carry != 0#u64) = true := by simp [hz]
    rw [ite_eq_right hbz]
    rw [compare_correct c _ _ (uint256_slice_length low) (uint256_slice_length d), Std.bind_ok]
    have hvzero : coefficientValue low = value := by simpa [hzv] using hv'
    by_cases hc : value < coefficientValue d
    · have he : compare (wordsValue low.to_slice.val) (wordsValue d.to_slice.val) = .lt := by
        apply Nat.compare_eq_lt.mpr
        simpa only [slice_array_val, ← coefficient_words, hvzero] using hc
      simp only [he, Std.bind_ok, ite_true]
      exact ⟨q, low, rfl, by rw [hvzero, Nat.mod_eq_of_lt hc]⟩
    · have he : compare (wordsValue low.to_slice.val) (wordsValue d.to_slice.val) ≠ .lt := by
        intro hh
        apply hc
        simpa only [slice_array_val, ← coefficient_words, hvzero] using Nat.compare_eq_lt.mp hh
      generalize hr' : compare (wordsValue low.to_slice.val) (wordsValue d.to_slice.val) = cmp at he ⊢
      cases cmp with
      | lt => exact (he rfl).elim
      | eq | gt =>
        simpa only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] using conclude_sub (by omega)
  · have hzv : carry.val = 1 := by
      have hne : carry.val ≠ 0 := fun h => hz ((UScalar.eq_equiv ..).mpr h)
      omega
    have hbz : (carry != 0#u64) = true := by simpa only [bne_iff_ne] using hz
    have hge : coefficientValue d ≤ value := by
      have hvd := coefficient_bound d
      rw [hzv, Nat.one_mul] at hv'
      omega
    simpa only [hbz, ite_true] using conclude_sub hge

private theorem mod_prefix_step (a b m k : Nat) :
    ((a % m) * k + b) % m = (a * k + b) % m := by
  rw [← Nat.mod_add_mod ((a % m) * k) m b, Nat.mod_mul_mod, Nat.mod_add_mod]

private theorem bit_loop_correct {w : Usize} (c : Contracts) (n q : Array U64 w)
    (d r : Uint256) (i : Usize) (width : U32)
    (hi : i.val < n.length) (hw : width.val ≤ 64) (hr : coefficientValue r < coefficientValue d) :
    fixed_division.restoring_limb_div_rem_loop0_loop0 ⟨⟨0#u32, width⟩⟩ n d q r i
      ⦃ out => coefficientValue out.2 =
        (coefficientValue r * 2^width.val + (n.val[i.val]'(hi)).val % 2^width.val) %
          coefficientValue d ⦄ := by
  let word := (n.val[i.val]'(hi)).val
  let m := coefficientValue d
  let target := (coefficientValue r * 2^width.val + word % 2^width.val) % m
  let inv (s : RevRange U32 × Array U64 w × Uint256) : Prop :=
    s.1.iter.start.val = 0 ∧ s.1.iter.end.val ≤ 64 ∧ coefficientValue s.2.2 < m ∧
    (coefficientValue s.2.2 * 2^s.1.iter.end.val + word % 2^s.1.iter.end.val) % m = target
  unfold fixed_division.restoring_limb_div_rem_loop0_loop0
  refine @loop.spec_decr_nat (RevRange U32 × Array U64 w × Uint256)
    (Array U64 w × Uint256) (fun s => s.1.iter.end.val) inv
    (fun out => coefficientValue out.2 = target)
    (fun (it, q, r) => fixed_division.restoring_limb_div_rem_loop0_loop0.body n d i it q r)
    _ ?_ ?_
  · rintro ⟨it, q', r'⟩ ⟨hstart, hwidth, hrem, heq⟩
    dsimp only at hstart hwidth hrem heq
    change (fixed_division.restoring_limb_div_rem_loop0_loop0.body n d i it q' r') ⦃ _ ⦄
    obtain ⟨o, it', hnext, hshape⟩ := next_rev_range
      core.clone.CloneU32 core.cmp.PartialOrdU32 (fun _ _ => rfl) it
    by_cases h : it.iter.start.val < it.iter.end.val
    · rw [ite_eq_left h] at hshape
      obtain ⟨ho, hend, hstart'⟩ := hshape
      let bit := it'.iter.end
      have hb : bit.val < 64 := by change it'.iter.end.val < 64; omega
      obtain ⟨q'', r'', hrun, hvalue⟩ :=
        remainder_bit c n q' d r' i it it' bit (ho ▸ hnext) hi hb hrem
      rw [hrun, WP.spec_ok]
      change (it'.iter.start.val = 0 ∧ it'.iter.end.val ≤ 64 ∧ coefficientValue r'' < m ∧
        (coefficientValue r'' * 2^bit.val + word % 2^bit.val) % m = target) ∧
        it'.iter.end.val < it.iter.end.val
      have hmod : 0 < m := by omega
      change coefficientValue r'' = (coefficientValue r' * 2 + word / 2^bit.val % 2) % m at hvalue
      refine ⟨⟨by rwa [hstart'], by omega, by rw [hvalue]; exact Nat.mod_lt _ hmod, ?_⟩, by omega⟩
      rw [hvalue, mod_prefix_step, ← heq, ← hend, Nat.mod_pow_succ, pow_succ]
      congr 1
      ring
    · rw [ite_eq_right h] at hshape
      unfold fixed_division.restoring_limb_div_rem_loop0_loop0.body
      rw [hnext, Std.bind_ok, hshape.1]
      change (.ok (.done (q', r')) : Result (ControlFlow
        (RevRange U32 × Array U64 w × Uint256) (Array U64 w × Uint256))) ⦃ _ ⦄
      rw [WP.spec_ok]
      have hz : it.iter.end.val = 0 := by omega
      rw [hz, pow_zero, Nat.mod_one, Nat.mul_one, Nat.add_zero, Nat.mod_eq_of_lt hrem] at heq
      exact heq
  · exact ⟨rfl, hw, hr, rfl⟩

private theorem bitWidth_bounds (x : U64) :
    bitWidth x.val ≤ 64 ∧ x.val < 2 ^ bitWidth x.val := by
  unfold bitWidth
  by_cases h : x.val = 0
  · simp [h]
  · rw [ite_eq_right h]
    have hx := U64.lt_succ_max x
    change x.val < 2^64 at hx
    exact ⟨by have := (Nat.log2_lt h).mpr hx; omega,
      (Nat.log2_lt h).mp (Nat.lt_succ_self _)⟩

private theorem word_prefix_step {xs : List U64} {i : Nat} (hi : i < xs.length) :
    wordsValue (xs.take (i + 1)) = wordsValue (xs.take i) + radix^i * xs[i].val := by
  rw [List.take_succ_eq_append_getElem hi, words_append]
  simp [List.length_take, Nat.min_eq_left (by omega : i ≤ xs.length)]

private theorem word_loop_correct {w : Usize} (c : Contracts) (n : Array U64 w) (d : Uint256)
    (hd : 0 < coefficientValue d) (count : Usize) (trim : Trimmed n.val count.val) :
    fixed_division.restoring_limb_div_rem_loop0 ⟨⟨0#usize, count⟩⟩ n d
        (Array.repeat w 0#u64) (Array.repeat 4#usize 0#u64) count
      ⦃ out => coefficientValue out.2 = wordsValue n.val % coefficientValue d ⦄ := by
  let m := coefficientValue d
  let target := wordsValue n.val % m
  let inv (s : RevRange Usize × Array U64 w × Uint256) : Prop :=
    s.1.iter.start.val = 0 ∧ s.1.iter.end.val ≤ count.val ∧ coefficientValue s.2.2 < m ∧
    (s.1.iter.end.val = count.val → coefficientValue s.2.2 = 0) ∧
    (coefficientValue s.2.2 * radix^s.1.iter.end.val +
      wordsValue (n.val.take s.1.iter.end.val)) % m = target
  unfold fixed_division.restoring_limb_div_rem_loop0
  refine @loop.spec_decr_nat (RevRange Usize × Array U64 w × Uint256)
    (Array U64 w × Uint256) (fun s => s.1.iter.end.val) inv
    (fun out => coefficientValue out.2 = target)
    (fun (it, q, r) => fixed_division.restoring_limb_div_rem_loop0.body n d count it q r)
    _ ?_ ?_
  · rintro ⟨it, q, r⟩ ⟨hs, hc, hr, hfirst, heq⟩
    dsimp only at hs hc hr hfirst heq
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
            coefficientValue r * 2^width.val + (n.val[i.val]'(hib)).val % 2^width.val =
              coefficientValue r * radix + (n.val[i.val]'(hib)).val ⦄ := by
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
          change 64 ≤ 64 ∧ coefficientValue r * radix + _ % radix = _
          rw [Nat.mod_eq_of_lt hword]
          exact ⟨Nat.le_refl _, rfl⟩
      apply WP.spec_bind hwidth
      rintro width ⟨hw, heqWidth⟩
      simp only [core.iter.traits.iterator.Iterator.rev.trait_default,
        core.iter.traits.iterator.Iterator.rev.default, Std.bind_ok]
      apply WP.spec_bind (bit_loop_correct c n q d r i width hib hw hr)
      rintro ⟨q', r'⟩ hR
      change coefficientValue r' = _ at hR
      rw [heqWidth] at hR
      change (ok (cont (it', q', r')) :
        Result (ControlFlow (RevRange Usize × Array U64 w × Uint256)
          (Array U64 w × Uint256))) ⦃ _ ⦄
      rw [WP.spec_ok]
      change (it'.iter.start.val = 0 ∧ i.val ≤ count.val ∧ coefficientValue r' < m ∧
        (i.val = count.val → coefficientValue r' = 0) ∧
        (coefficientValue r' * radix^i.val + wordsValue (n.val.take i.val)) % m = target) ∧
        i.val < it.iter.end.val
      change i.val + 1 = it.iter.end.val at hend
      refine ⟨⟨by rwa [hstart'], by omega, by rw [hR]; exact Nat.mod_lt _ hd,
        fun h => by omega, ?_⟩, by omega⟩
      rw [hR, mod_prefix_step, ← heq, ← hend, word_prefix_step hib, pow_succ]
      congr 1
      ring
    · rw [ite_eq_right h] at hshape
      rw [hshape.1]
      change (.ok (.done (q, r)) : Result (ControlFlow
        (RevRange Usize × Array U64 w × Uint256) (Array U64 w × Uint256))) ⦃ _ ⦄
      rw [WP.spec_ok]
      have hz : it.iter.end.val = 0 := by omega
      rw [hz, pow_zero, List.take_zero, words_nil, Nat.mul_one, Nat.add_zero,
        Nat.mod_eq_of_lt hr] at heq
      exact heq
  · change 0 = 0 ∧ count.val ≤ count.val ∧ coefficientValue (Array.repeat 4#usize 0#u64) < m ∧ _
    simpa [coefficient_words, trim.value, m, target] using hd

private theorem restoring_correct {w : Usize} (c : Contracts) (n : Array U64 w)
    (d : Uint256) (hd : 0 < coefficientValue d) (hn : n.val.length = 4 ∨ n.val.length = 8) :
    fixed_division.restoring_limb_div_rem n d
      ⦃ out => coefficientValue out.2 = wordsValue n.val % coefficientValue d ⦄ := by
  obtain ⟨count, hc, ht⟩ := integer_words_correct c n.to_slice (by simpa using hn)
  rw [slice_array_val] at ht
  unfold fixed_division.restoring_limb_div_rem
  simp only [Std.lift, Std.bind_ok, hc, core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default]
  exact word_loop_correct c n d hd count ht

theorem division_remainder_correct {w : Usize} (c : Contracts) (n : Array U64 w)
    (d : Uint256) (hd : 0 < coefficientValue d) (hn : n.val.length = 4 ∨ n.val.length = 8) :
    ∃ q r, fixed_division.fixed_limb_div_rem n d = .ok (q, r) ∧
      coefficientValue r = wordsValue n.val % coefficientValue d := by
  obtain ⟨count, hc, ht⟩ := integer_words_correct c n.to_slice (by simpa using hn)
  rw [slice_array_val] at ht
  have branch : fixed_division.fixed_limb_div_rem n d =
      _root_.Feelite.FixedLimbDivision.divide payload.integer_words Uint256.cmp_mag
        fixed_division.restoring_limb_div_rem n d := by
    unfold fixed_division.fixed_limb_div_rem _root_.Feelite.FixedLimbDivision.divide
    simp only [Std.lift, Std.bind_ok, div_word.div_word]
    rfl
  rw [branch]
  refine _root_.Feelite.FixedLimbDivision.correct n d hd hc ht.1 ht.value
    (fun a => cmp_mag_correct c a d) (restoring_correct c n d hd hn) ?_
  intro q r small eq
  change wordsValue n.val = wordsValue q.val * coefficientValue d + coefficientValue r at eq
  change coefficientValue r < coefficientValue d at small
  rw [eq, Nat.mul_comm (wordsValue q.val), Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt small]

end Feelite.DecimalModuloProof
