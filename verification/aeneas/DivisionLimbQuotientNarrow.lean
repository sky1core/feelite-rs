import FixedLimbDivision
import DivisionLimbQuotient

/-!
Conditional fixed division proof with the exact contracts used by the
existing division proof. The proof bodies are replayed with their unused
`Contracts` fields removed; no product/extracted definitions are changed.
-/

set_option maxHeartbeats 1600000

namespace Feelite.DivisionLimbQuotientNarrow
open Aeneas Aeneas.Std Result ControlFlow
open Feelite.DivisionSpec Feelite.DivisionCorePremises Feelite.DivisionProof
open feelite_decnum
open private extractedIterCmp extractedMapOr extractedRPosition from DivisionCorePremises
open private search_used from DivisionWordProofs

def IterCmpPremise : Prop :=
  ∀ (a b : WordIter), a.i = 0 → b.i = 0 →
    a.slice.val.length = 4 → b.slice.val.length = 4 →
    extractedIterCmp ⟨a⟩ ⟨b⟩ = cmpRevWords ⟨a⟩ ⟨b⟩

structure CmpRPosition : Prop where
  iterCmp : IterCmpPremise
  rPosition : ∀ it, it.i = 0 → (it.slice.val.length = 4 ∨ it.slice.val.length = 5 ∨ it.slice.val.length = 8) →
    ∀ i rest₀, rPositionModel it = .ok (i, rest₀) → ∃ rest, extractedRPosition it = .ok (i, rest)

structure Primitives : Prop where
  iterCmp : IterCmpPremise
  rPosition : ∀ it, it.i = 0 → (it.slice.val.length = 4 ∨ it.slice.val.length = 5 ∨ it.slice.val.length = 8) →
    ∀ i rest₀, rPositionModel it = .ok (i, rest₀) → ∃ rest, extractedRPosition it = .ok (i, rest)
  combine : CombinePremise radix_carry.combine_equal_width.byOp

theorem Primitives.cmpRPosition (c : Primitives) : CmpRPosition :=
  ⟨c.iterCmp, c.rPosition⟩

theorem integer_words_correct_std (c : CmpRPosition) (s : Slice U64)
    (hsize : s.val.length = 4 ∨ s.val.length = 5 ∨ s.val.length = 8) :
    ∃ u, payload.integer_words s = .ok u ∧ Trimmed s.val u.val := by
  unfold payload.integer_words
  simp only [core.slice.Slice.iter, Std.bind_ok]
  change ∃ u, Std.bind (extractedRPosition ⟨s, 0⟩)
    (fun (o, _) => extractedMapOr o) = .ok u ∧ _
  rw [search_bind (c.rPosition ⟨s, 0⟩ rfl hsize) _ fun _ _ _ => rfl]
  simpa only [rPositionModel] using
    search_used (bound := 8) ⟨rfl, fun _ _ => rfl⟩ s.val s rfl (by omega)

theorem integer_words_correct_narrow (c : Primitives) (s : Slice U64)
    (hsize : s.val.length = 4 ∨ s.val.length = 5 ∨ s.val.length = 8) :
    ∃ u, payload.integer_words s = .ok u ∧ Trimmed s.val u.val :=
  integer_words_correct_std c.cmpRPosition s hsize

theorem compare_four (cmp : IterCmpPremise) (a b : Slice U64)
    (ha : a.val.length = 4) (hb : b.val.length = 4) :
    payload.compare_equal_width core.cmp.OrdU64 a b =
      .ok (compare (wordsValue a.val) (wordsValue b.val)) := by
  unfold payload.compare_equal_width
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default, Std.bind_ok]
  exact cmp ⟨a, 0⟩ ⟨b, 0⟩ rfl rfl ha hb

theorem compare_correct_narrow (c : Primitives) (a b : Slice U64)
    (ha : a.val.length = 4) (hb : b.val.length = 4) :
    payload.compare_equal_width core.cmp.OrdU64 a b =
      .ok (compare (wordsValue a.val) (wordsValue b.val)) :=
  compare_four c.iterCmp a b ha hb

theorem cmp_mag_correct_std (c : CmpRPosition) (a b : Uint256) :
    ∃ o, Uint256.cmp_mag a b = .ok o ∧
      (o.val < 0 ↔ coefficientValue a < coefficientValue b) := by
  unfold Uint256.cmp_mag
  simp only [Std.lift, Std.bind_ok,
    compare_four c.iterCmp _ _ (uint256_slice_length a) (uint256_slice_length b),
    slice_array_val, ← coefficient_words]
  change ∃ o, (match compare (coefficientValue a) (coefficientValue b) with
    | .lt => ok (-1)#i8 | .eq => ok 0#i8 | .gt => ok 1#i8) = .ok o ∧ _
  generalize heq : compare (coefficientValue a) (coefficientValue b) = ord
  cases ord with
  | lt => exact ⟨_, rfl, by simp [Nat.compare_eq_lt.mp heq]⟩
  | eq => exact ⟨_, rfl, by simp [Nat.compare_eq_eq.mp heq]⟩
  | gt => exact ⟨_, rfl, by simp [(Nat.compare_eq_gt.mp heq).not_gt]⟩

theorem cmp_mag_correct_narrow (c : Primitives) (a b : Uint256) :
    ∃ o, Uint256.cmp_mag a b = .ok o ∧
      (o.val < 0 ↔ coefficientValue a < coefficientValue b) :=
  cmp_mag_correct_std c.cmpRPosition a b

theorem wrapping_sub_correct_narrow (c : Primitives) (a b : Uint256) :
    ∃ borrow s, radix_carry.combine_equal_width a.to_slice b.to_slice true = .ok (borrow, s) ∧
      coefficientValue (Array.from_slice a s) =
        (((coefficientValue a : Int) - coefficientValue b) % (capacity : Int)).toNat := by
  obtain ⟨borrow, low, h, hl, hv, _⟩ :=
    c.combine a.to_slice b.to_slice (uint256_slice_length a) (uint256_slice_length b)
  refine ⟨borrow, low, h, ?_⟩
  rw [coefficient_words, Array.from_slice_val _ _ hl]
  simpa only [slice_array_val, ← coefficient_words] using hv

theorem wrapping_sub_from_decomposition_narrow (c : Primitives) (low divisor : Uint256)
    (high value : Nat) (h : coefficientValue low + high * capacity = value)
    (hge : coefficientValue divisor ≤ value)
    (hlt : value - coefficientValue divisor < capacity) :
    ∃ borrow s, radix_carry.combine_equal_width low.to_slice divisor.to_slice true = .ok (borrow, s) ∧
      coefficientValue (Array.from_slice low s) = value - coefficientValue divisor := by
  obtain ⟨borrow, s, hrun, hv⟩ := wrapping_sub_correct_narrow c low divisor
  refine ⟨borrow, s, hrun, ?_⟩
  have heq : (coefficientValue low : Int) - coefficientValue divisor =
      ((value - coefficientValue divisor : Nat) : Int) - (high : Int) * (capacity : Int) := by
    have hh := congrArg ((↑) : Nat → Int) h
    push_cast at hh
    omega
  rw [hv, heq, Int.sub_emod, Int.mul_emod_left, Int.sub_zero, Int.emod_emod]
  have hpos : (0 : Int) ≤ ((value - coefficientValue divisor : Nat) : Int) := by omega
  rw [Int.emod_eq_of_lt hpos (by exact_mod_cast hlt), Int.toNat_natCast]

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

private theorem subtract_when_ge {w : Usize} {β : Type} (c : Primitives) (q : Array U64 w)
    (r d : Uint256) (i : Usize) (bit : U32) (hi : i.val < q.length) (hb : bit.val < 64)
    (hzero : (q.val[i.val]!).val % 2 ^ (bit.val + 1) = 0)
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
      coefficientValue r' = value - coefficientValue d ∧
      wordsValue q'.val = wordsValue q.val + 2 ^ bit.val * radix ^ i.val ∧
      (q'.val[i.val]!).val % 2 ^ bit.val = 0 ∧
      (∀ j : Nat, j < i.val → q'.val[j]! = q.val[j]!) := by
  have hlt' : value - coefficientValue d < capacity := by
    have := coefficient_bound d
    omega
  obtain ⟨borrow, lo, hrun, hvalue⟩ :=
    wrapping_sub_from_decomposition_narrow c r d high value h hge hlt'
  obtain ⟨q', hq, hqv, hqzero, hkeep⟩ := quotient_set_bit q i bit hi hb hzero
  refine ⟨q', Array.from_slice r lo, ?_, hvalue, hqv, hqzero, hkeep⟩
  simp only [Array.to_slice_mut, Std.lift, Std.bind_ok]
  change Std.bind (radix_carry.combine_equal_width r.to_slice d.to_slice true) _ = _
  rw [hrun, Std.bind_ok]
  change (do
    let mask ← 1#u64 <<< bit
    let word ← Array.index_usize q i
    let out ← Array.update q i (word ||| mask)
    finish out (Array.from_slice r lo)) = _
  have chain := congrArg (fun m : Result (Array U64 w) => Std.bind m (fun out =>
    finish out (Array.from_slice r lo))) hq
  simpa only [Std.bind_tc_eq, Std.bind_assoc, Std.bind_ok] using chain

private theorem remainder_bit {w : Usize} (c : Primitives) (n q : Array U64 w)
    (d r : Uint256) (i : Usize) (before after : RevRange U32) (bit : U32)
    (hnext : core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (rangeStep core.clone.CloneU32 core.cmp.PartialOrdU32) before = .ok (some bit, after))
    (hi : i.val < n.length) (hb : bit.val < 64) (hr : coefficientValue r < coefficientValue d)
    (hzero : (q.val[i.val]!).val % 2 ^ (bit.val + 1) = 0) :
    ∃ q' r', fixed_division.restoring_limb_div_rem_loop0_loop0.body n d i before q r =
      .ok (.cont (after, q', r')) ∧
      let x := coefficientValue r * 2 + (n.val[i.val]'hi).val / 2^bit.val % 2
      coefficientValue r' < coefficientValue d ∧
      wordsValue q'.val * coefficientValue d + coefficientValue r' * (2 ^ bit.val * radix ^ i.val) =
        wordsValue q.val * coefficientValue d + x * (2 ^ bit.val * radix ^ i.val) ∧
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
    coefficientValue r' < coefficientValue d ∧
    wordsValue q'.val * coefficientValue d + coefficientValue r' * (2 ^ bit.val * radix ^ i.val) =
      wordsValue q.val * coefficientValue d + value * (2 ^ bit.val * radix ^ i.val) ∧
    (q'.val[i.val]!).val % 2 ^ bit.val = 0 ∧
    (∀ j : Nat, j < i.val → q'.val[j]! = q.val[j]!)
  have conclude_sub (hge : coefficientValue d ≤ value) :
      ∃ q' r', sub = ok (cont (it, q', r')) ∧
        coefficientValue r' < coefficientValue d ∧
        wordsValue q'.val * coefficientValue d + coefficientValue r' * (2 ^ bit.val * radix ^ i.val) =
          wordsValue q.val * coefficientValue d + value * (2 ^ bit.val * radix ^ i.val) ∧
        (q'.val[i.val]!).val % 2 ^ bit.val = 0 ∧
        (∀ j : Nat, j < i.val → q'.val[j]! = q.val[j]!) := by
    obtain ⟨out, rem, hrun', hrem, hquot, hz', hkeep⟩ :=
      subtract_when_ge c q low d i bit hq hb hzero carry.val value hv' hge hlt
        (fun q r => ok (cont (it, q, r)))
    refine ⟨out, rem, ?_, by omega, ?_, hz', hkeep⟩
    · simpa only [sub, Std.lift, Std.bind_ok] using hrun'
    · let weight := 2 ^ bit.val * radix ^ i.val
      calc
        _ = wordsValue q.val * coefficientValue d +
            (coefficientValue d + coefficientValue rem) * weight := by rw [hquot]; dsimp [weight]; ring
        _ = _ := by rw [hrem, Nat.add_sub_of_le hge]
  by_cases hz : carry = 0#u64
  · have hzv : carry.val = 0 := by rw [hz]; rfl
    have hbz : ¬(carry != 0#u64) = true := by simp [hz]
    rw [ite_eq_right hbz]
    rw [compare_correct_narrow c _ _ (uint256_slice_length low) (uint256_slice_length d), Std.bind_ok]
    have hvzero : coefficientValue low = value := by simpa [hzv] using hv'
    by_cases hc : value < coefficientValue d
    · have he : compare (wordsValue low.to_slice.val) (wordsValue d.to_slice.val) = .lt := by
        apply Nat.compare_eq_lt.mpr
        simpa only [slice_array_val, ← coefficient_words, hvzero] using hc
      simp only [he, Std.bind_ok, ite_true]
      refine ⟨q, low, rfl, hvzero ▸ hc, by rw [hvzero], ?_, fun _ _ => rfl⟩
      exact Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 2 (Nat.le_succ _)).trans
        (Nat.dvd_of_mod_eq_zero hzero))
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

private theorem bit_loop_correct {w : Usize} (c : Primitives) (n q : Array U64 w)
    (d r : Uint256) (i : Usize) (width : U32)
    (hi : i.val < n.length) (hw : width.val ≤ 64) (hr : coefficientValue r < coefficientValue d)
    (hq : (q.val[i.val]!).val % 2 ^ width.val = 0) :
    fixed_division.restoring_limb_div_rem_loop0_loop0 ⟨⟨0#u32, width⟩⟩ n d q r i
      ⦃ out => coefficientValue out.2 < coefficientValue d ∧
        wordsValue out.1.val * coefficientValue d + coefficientValue out.2 * radix ^ i.val =
          wordsValue q.val * coefficientValue d +
            (coefficientValue r * 2 ^ width.val + (n.val[i.val]'hi).val % 2 ^ width.val) *
              radix ^ i.val ∧
        ∀ j : Nat, j < i.val → out.1.val[j]! = q.val[j]! ⦄ := by
  let word := (n.val[i.val]'hi).val
  let m := coefficientValue d
  let weight := radix ^ i.val
  let balance (out : Array U64 w × Uint256) (k : Nat) :=
    wordsValue out.1.val * m + (coefficientValue out.2 * 2 ^ k + word % 2 ^ k) * weight
  let target := balance (q, r) width.val
  let inv (s : RevRange U32 × Array U64 w × Uint256) : Prop :=
    s.1.iter.start.val = 0 ∧ s.1.iter.end.val ≤ 64 ∧ coefficientValue s.2.2 < m ∧
    (s.2.1.val[i.val]!).val % 2 ^ s.1.iter.end.val = 0 ∧
    balance s.2 s.1.iter.end.val = target ∧ (∀ j : Nat, j < i.val → s.2.1.val[j]! = q.val[j]!)
  unfold fixed_division.restoring_limb_div_rem_loop0_loop0
  refine @loop.spec_decr_nat (RevRange U32 × Array U64 w × Uint256)
    (Array U64 w × Uint256) (fun s => s.1.iter.end.val) inv _ 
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
        remainder_bit c n q' d r' i it it' bit (ho ▸ hnext) hi hb hrem hdiv'
      rw [hrun, WP.spec_ok]
      change inv (it', q'', r'') ∧ it'.iter.end.val < it.iter.end.val
      refine ⟨⟨by change it'.iter.start.val = 0; rwa [hstart'], Nat.le_of_lt hb, hsmall, hzero, ?_, ?_⟩, by omega⟩
      · change balance (q'', r'') bit.val = target
        rw [← heq, ← hend]
        dsimp [balance]
        rw [Nat.mod_pow_succ, pow_succ]
        change wordsValue q''.val * m + coefficientValue r'' * (2 ^ bit.val * weight) =
          wordsValue q'.val * m + (coefficientValue r' * 2 + word / 2 ^ bit.val % 2) *
            (2 ^ bit.val * weight) at harr
        calc
          _ = (wordsValue q''.val * m + coefficientValue r'' * (2 ^ bit.val * weight)) +
                (word % 2 ^ bit.val) * weight := by ring
          _ = _ := by
            rw [harr]
            change _ = wordsValue q'.val * m +
              (coefficientValue r' * (2 ^ bit.val * 2) +
                (word % 2 ^ bit.val + 2 ^ bit.val * (word / 2 ^ bit.val % 2))) * weight
            ring
      · intro j hj
        exact (hslots j hj).trans (hkeep j hj)
    · rw [ite_eq_right h] at hshape
      unfold fixed_division.restoring_limb_div_rem_loop0_loop0.body
      rw [hnext, Std.bind_ok, hshape.1]
      change (.ok (.done (q', r')) : Result (ControlFlow
        (RevRange U32 × Array U64 w × Uint256) (Array U64 w × Uint256))) ⦃ _ ⦄
      rw [WP.spec_ok]
      have hz : it.iter.end.val = 0 := by omega
      rw [hz] at heq
      refine ⟨hrem, ?_, hkeep⟩
      simpa [balance, target, m, word, weight, Nat.mod_one] using heq
  · exact ⟨rfl, hw, hr, hq, rfl, fun _ _ => rfl⟩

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

private theorem word_loop_correct {w : Usize} (c : Primitives) (n : Array U64 w) (d : Uint256)
    (hd : 0 < coefficientValue d) (count : Usize) (trim : Trimmed n.val count.val) :
    fixed_division.restoring_limb_div_rem_loop0 ⟨⟨0#usize, count⟩⟩ n d
        (Array.repeat w 0#u64) (Array.repeat 4#usize 0#u64) count
      ⦃ out => coefficientValue out.2 < coefficientValue d ∧
        wordsValue n.val = wordsValue out.1.val * coefficientValue d + coefficientValue out.2 ⦄ := by
  let m := coefficientValue d
  let target := wordsValue n.val
  let inv (s : RevRange Usize × Array U64 w × Uint256) : Prop :=
    s.1.iter.start.val = 0 ∧ s.1.iter.end.val ≤ count.val ∧ coefficientValue s.2.2 < m ∧
    (s.1.iter.end.val = count.val → coefficientValue s.2.2 = 0) ∧
    (∀ j : Nat, j < s.1.iter.end.val → s.2.1.val[j]! = 0#u64) ∧
    wordsValue s.2.1.val * m + coefficientValue s.2.2 * radix^s.1.iter.end.val +
      wordsValue (n.val.take s.1.iter.end.val) = target
  unfold fixed_division.restoring_limb_div_rem_loop0
  refine @loop.spec_decr_nat (RevRange Usize × Array U64 w × Uint256)
    (Array U64 w × Uint256) (fun s => s.1.iter.end.val) inv
    (fun out => coefficientValue out.2 < m ∧ target = wordsValue out.1.val * m + coefficientValue out.2)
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
      have hq : (q.val[i.val]!).val % 2 ^ width.val = 0 := by
        rw [hz _ (by change it'.iter.end.val < it.iter.end.val; omega)]
        exact Nat.zero_mod _
      apply WP.spec_bind (bit_loop_correct c n q d r i width hib hw hr hq)
      rintro ⟨q', r'⟩ ⟨hsmall, hR, hkeep⟩
      dsimp only at hsmall hR hkeep
      rw [heqWidth] at hR
      change (ok (cont (it', q', r')) :
        Result (ControlFlow (RevRange Usize × Array U64 w × Uint256)
          (Array U64 w × Uint256))) ⦃ _ ⦄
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
      · change wordsValue q'.val * m + coefficientValue r' * radix ^ i.val +
          wordsValue (n.val.take i.val) = target
        rw [hR, ← heq, ← hend, word_prefix_step hib, pow_succ]
        ring
    · rw [ite_eq_right h] at hshape
      rw [hshape.1]
      change (.ok (.done (q, r)) : Result (ControlFlow
        (RevRange Usize × Array U64 w × Uint256) (Array U64 w × Uint256))) ⦃ _ ⦄
      rw [WP.spec_ok]
      have hz : it.iter.end.val = 0 := by omega
      rw [hz, pow_zero, List.take_zero, words_nil, Nat.mul_one, Nat.add_zero] at heq
      exact ⟨hr, heq.symm⟩
  · change 0 = 0 ∧ count.val ≤ count.val ∧ coefficientValue (Array.repeat 4#usize 0#u64) < m ∧ _
    have hzero : coefficientValue (Array.repeat 4#usize 0#u64) = 0 := by
      simp [coefficient_words]
    refine ⟨rfl, le_rfl, by simpa [hzero, m] using hd, fun _ => hzero, ?_, ?_⟩
    · intro j hj
      rw [Array.repeat_val, getElem!_pos]
      · exact List.getElem_replicate _
      · have hn := n.property
        simpa using hj.trans_le (trim.1.trans_eq hn)
    · simp [hzero, target, trim.value]

private theorem restoring_correct {w : Usize} (c : Primitives) (n : Array U64 w)
    (d : Uint256) (hd : 0 < coefficientValue d) (hn : n.val.length = 4 ∨ n.val.length = 5 ∨ n.val.length = 8) :
    fixed_division.restoring_limb_div_rem n d
      ⦃ out => coefficientValue out.2 < coefficientValue d ∧
        wordsValue n.val = wordsValue out.1.val * coefficientValue d + coefficientValue out.2 ⦄ := by
  obtain ⟨count, hc, ht⟩ := integer_words_correct_narrow c n.to_slice (by simpa using hn)
  rw [slice_array_val] at ht
  unfold fixed_division.restoring_limb_div_rem
  simp only [Std.lift, Std.bind_ok, hc, core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default]
  exact word_loop_correct c n d hd count ht

theorem division_correct_narrow {w : Usize} (c : Primitives) (n : Array U64 w)
    (d : Uint256) (hd : 0 < coefficientValue d) (hn : n.val.length = 4 ∨ n.val.length = 5 ∨ n.val.length = 8) :
    ∃ q r, fixed_division.fixed_limb_div_rem n d = .ok (q, r) ∧
      coefficientValue r < coefficientValue d ∧
      wordsValue n.val = wordsValue q.val * coefficientValue d + coefficientValue r := by
  obtain ⟨count, hc, ht⟩ := integer_words_correct_narrow c n.to_slice (by simpa using hn)
  rw [slice_array_val] at ht
  have branch : fixed_division.fixed_limb_div_rem n d =
      _root_.Feelite.FixedLimbDivision.divide payload.integer_words Uint256.cmp_mag
        fixed_division.restoring_limb_div_rem n d := by
    unfold fixed_division.fixed_limb_div_rem _root_.Feelite.FixedLimbDivision.divide
    simp only [Std.lift, Std.bind_ok, div_word.div_word]
    rfl
  rw [branch]
  refine _root_.Feelite.FixedLimbDivision.correct n d hd hc ht.1 ht.value
    (fun a => cmp_mag_correct_narrow c a d) (restoring_correct c n d hd hn) ?_
  exact fun _ _ small eq => ⟨small, eq⟩

theorem fixed_scaled_div_rem_correct_narrow (c : Primitives) (n d : Uint256)
    (hd : 0 < coefficientValue d) :
    ∃ q r, fixed_division.fixed_scaled_div_rem n d = .ok (q, r) ∧
      coefficientValue r < coefficientValue d ∧
      coefficientValue n = coefficientValue q * coefficientValue d + coefficientValue r := by
  obtain ⟨q, r, h, hr, he⟩ := division_correct_narrow c n d hd (Or.inl (uint256_length n))
  refine ⟨q, r, ?_, hr, he⟩
  unfold fixed_division.fixed_scaled_div_rem
  rw [h, Std.bind_ok]
  rfl

#print axioms fixed_scaled_div_rem_correct_narrow

end Feelite.DivisionLimbQuotientNarrow
