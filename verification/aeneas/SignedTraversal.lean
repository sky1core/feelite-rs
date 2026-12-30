import LimbTraversal
import AggregateArithmetic

namespace Feelite.SignedTraversal

open Aeneas Aeneas.Std
open MappedWords
open AddToWords (Carry Borrow)
open AddTo (pad)
open DivisionProof (checked)
open feelite_decnum.radix_carry (LimbOp)
open feelite_decnum.wide.mean.limb_workspace
open feelite_decnum.wide.mean.limb_workspace.add_to (closure visit)
open LimbTraversal (wordAt)

structure Contract (lib : Calls closure) : Prop where
  copied : ∀ o, lib.copied core.marker.CopyU64 o = .ok o
  enumerate : ∀ s, lib.enumerate ⟨s, 0⟩ = MappedWords.enumerate ⟨s, 0⟩
  map : ∀ s f, lib.map ⟨⟨s, 0⟩, 0#usize⟩ f = MappedWords.map ⟨⟨s, 0⟩, 0#usize⟩ f
  intoIter : ∀ s f, lib.intoIter ⟨⟨⟨s, 0⟩, 0#usize⟩, f⟩ =
    MappedWords.intoIter ⟨⟨⟨s, 0⟩, 0#usize⟩, f⟩
  step : ∀ (s : Slice U64) (i : Usize) f, i.val ≤ s.val.length →
    lib.next (visit lib) ⟨⟨⟨s, i.val⟩, i⟩, f⟩ =
      MappedWords.next (visit lib) ⟨⟨⟨s, i.val⟩, i⟩, f⟩

theorem realizable : Contract model :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

variable {lib : Calls closure}

private theorem readWord (copied : ∀ o, lib.copied core.marker.CopyU64 o = .ok o)
    (s : Slice U64) (i : Usize) (x y : U64) (rev sub : Bool)
    (get : s.val[i.val]?.getD 0#u64 = y) :
    visit lib (s, rev, LimbOp.ofSub sub) (i, x) =
      .ok (((if rev && sub then y else x), (if rev && sub then x else y), x),
        (s, rev, LimbOp.ofSub sub), id) := by
  have lookup : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U64) s i =
      .ok s.val[i.val]? := by
    change Result.ok s[i]? = _
    simp [getElem?_def]
  simp [visit, lookup, Std.bind_ok, copied, lift]
  cases v : s.val[i.val]? <;> simp [v] at get <;> subst y <;>
    cases rev <;> cases sub <;>
    simp [LimbOp.ofSub, core.option.Option.unwrap_or, Std.bind_ok] <;> rfl

abbrev MapState := Mapped closure

def state (a b : Slice U64) (rev sub : Bool) (i : Usize) : MapState :=
  ⟨⟨⟨a, i.val⟩, i⟩, (b, rev, LimbOp.ofSub sub)⟩

noncomputable def adapter (lib : Calls closure) : LimbTraversal.Adapter MapState where
  next := lib.next (visit lib)
  target m := m.iter.iter
  replace m out := { m with iter := { m.iter with iter := out } }
  replaced _ _ := rfl
  intoIter := lib.intoIter

theorem loop_eq (lib : Calls closure) : combine_loop lib = LimbTraversal.run (adapter lib) := rfl

theorem combine_eq (lib : Calls closure) : combine lib = LimbTraversal.combine (adapter lib) := rfl

def read (lib : Calls closure) (a b : Slice U64) (rev sub : Bool) : LimbTraversal.Read :=
  fun i l r => ∃ x, a.val[i.val]? = some x ∧
    visit lib (b, rev, LimbOp.ofSub sub) (i, x) =
      .ok ((l, r, x), (b, rev, LimbOp.ofSub sub), id)

private theorem reads (copied : ∀ o, lib.copied core.marker.CopyU64 o = .ok o)
    (a b : Slice U64) (rev sub : Bool) :
    let rhs := pad b.val a.val.length
    LimbTraversal.Reads (if rev && sub then rhs else a.val)
      (if rev && sub then a.val else rhs) (read lib a b rev sub) := by
  intro rhs i l r gl gr
  let x := if rev && sub then r else l
  let y := if rev && sub then l else r
  have left : a.val[i.val]? = some x := by
    cases sw : rev && sub <;> simp [x, sw] at gl gr ⊢ <;> assumption
  have right : rhs[i.val]? = some y := by
    cases sw : rev && sub <;> simp [y, sw] at gl gr ⊢ <;> assumption
  refine ⟨x, left, ?_⟩
  rw [readWord copied b i x y rev sub (wordAt b i _ y right)]
  cases sw : rev && sub <;> simp [x, y, sw]

theorem slots (std : Contract lib) (a b : Slice U64) (rev sub : Bool)
    (position : Nat → Prop) (endPos : position a.val.length) :
    LimbTraversal.Slots (adapter lib) (read lib a b rev sub) a (state a b rev sub) position := by
  refine ⟨?_, ?_⟩
  · intro i atEnd
    have h : ¬ i.val < a.len.val := by rw [Slice.len_val]; exact Nat.not_lt.mpr atEnd.ge
    have halt : core.slice.iter.IteratorIterMut.next (T := U64) ⟨a, i.val⟩ =
        .ok (none, ⟨a, i.val⟩, fun it _ => it) := dite_eq_right h
    simp only [adapter, state, std.step a i _ atEnd.le, MappedWords.next, halt,
      Std.bind_ok, Std.uncurry_apply_pair]
    exact ⟨_, _, rfl, rfl, by simpa [atEnd] using endPos⟩
  · rintro i j l r _ ⟨x, left, visitEq⟩ inc pos
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp left
    have valid : i.val < a.len.val := by rw [Slice.len_val]; exact lt
    have head : core.slice.iter.IteratorIterMut.next (T := U64) ⟨a, i.val⟩ =
        .ok (some x, ⟨a, j.val⟩, fun it o =>
          match o with
          | none => it
          | some w => { it with slice := it.slice.setAtNat i.val w }) := by
      unfold core.slice.iter.IteratorIterMut.next
      rw [dite_eq_left (show (⟨a, i.val⟩ : Words).i < a.len.val from valid), pos, ← eq]
      dsimp only
      congr 3
      funext it o
      cases o <;> rfl
    simp only [adapter, state, std.step a i _ lt.le, MappedWords.next, head, inc, visitEq,
      Std.bind_ok, Std.uncurry_apply_pair]
    exact ⟨x, _, rfl, fun _ _ _ p => ⟨rfl, p⟩⟩

private theorem lengths (a b : Slice U64) (rev sub : Bool) (fits : b.val.length ≤ a.val.length) :
    let rhs := pad b.val a.val.length
    (if rev && sub then rhs else a.val).length = a.val.length ∧
    (if rev && sub then rhs else a.val).length = (if rev && sub then a.val else rhs).length := by
  have size : (pad b.val a.val.length).length = a.val.length := by
    simp only [pad, List.length_append, List.length_replicate]; omega
  cases sw : rev && sub <;> simp [size]

theorem traversal (std : Contract lib) (ha : Carry) (hb : Borrow) (a b : Slice U64) (rev sub : Bool)
    (fits : b.val.length ≤ a.val.length) :
    ∃ carry, ∃ out : Slice U64,
      let rhs := pad b.val a.val.length
      AddToWords.run sub false (if rev && sub then rhs else a.val)
          (if rev && sub then a.val else rhs) = .ok (out.val, carry) ∧
      combine lib (state a b rev sub 0#usize) (LimbOp.ofSub sub) =
        .ok (carry, ⟨⟨⟨out, a.val.length⟩, 0#usize⟩, (b, rev, LimbOp.ofSub sub)⟩) := by
  obtain ⟨width, same⟩ := lengths a b rev sub fits
  obtain ⟨carry, out, endPos, _, run, call⟩ :=
    LimbTraversal.traversal (adapter lib) ha hb sub width same (reads std.copied a b rev sub)
      (slots std a b rev sub (· = a.val.length) rfl)
  rw [← loop_eq] at call
  refine ⟨carry, out.slice, run, ?_⟩
  have init : lib.intoIter (state a b rev sub 0#usize) = .ok (state a b rev sub 0#usize, id) :=
    std.intoIter a (b, rev, LimbOp.ofSub sub)
  simp only [combine, init, Std.bind_ok, Std.uncurry_apply_pair]
  change (Std.bind (combine_loop lib (adapter lib).target (LimbOp.ofSub sub) false
    (state a b rev sub 0#usize)) _) = _
  rw [call, Std.bind_ok]
  change out.i = a.val.length at endPos
  rw [← endPos]
  rfl

def write (e : Indexed) (undo : Indexed → Words) (words : MapState) (back : MapState → Indexed)
    (m : MapState) : Slice U64 :=
  let last := back { words with iter := { words.iter with iter := m.iter.iter } }
  (undo { e with iter := last.iter }).slice

def Access (lib : Calls closure) : Prop :=
  ∀ (a b : Slice U64) (rev sub : Bool), b.val.length ≤ a.val.length →
    ∃ e undo words back, lib.enumerate ⟨a, 0⟩ = .ok (e, undo) ∧
      lib.map e (b, rev, LimbOp.ofSub sub) = .ok (words, back) ∧
      LimbTraversal.Access (adapter lib) (read lib a b rev sub) a words (write e undo words back)

theorem access (std : Contract lib) : Access lib := by
  intro a b rev sub _
  refine ⟨⟨⟨a, 0⟩, 0#usize⟩, fun it => it.iter, state a b rev sub 0#usize,
    fun m => m.iter, ?_, std.map _ _, state a b rev sub, id, std.intoIter a _,
    slots std a b rev sub _ trivial, fun _ _ => rfl⟩
  simp only [std.enumerate, MappedWords.enumerate, core.iter.traits.iterator.Iterator.enumerate.default,
    Std.bind_ok]

open SignedSumAccumulatorSpec (Coeff)

private theorem resized (a : Coeff) (b : Slice U64) :
    ∃ v, alloc.vec.Vec.resize core.clone.CloneU64 a
      (core.cmp.impls.OrdUsize.max a.len b.len) 0#u64 = .ok v ∧
      v.val = pad a.val (max a.val.length b.val.length) ∧
      v.val.length = max a.val.length b.val.length := by
  let w := core.cmp.impls.OrdUsize.max a.len b.len
  have len : w.val = max a.val.length b.val.length := by
    unfold w core.cmp.impls.OrdUsize.max
    split
    · rename_i h
      change b.val.length < a.val.length at h
      rw [Nat.max_eq_left h.le]
      rfl
    · rename_i h
      change ¬ b.val.length < a.val.length at h
      rw [Nat.max_eq_right (Nat.le_of_not_lt h)]
      rfl
  obtain ⟨v, run, eq⟩ := checked (alloc.vec.Vec.resize_spec core.clone.CloneU64 a w 0#u64 rfl)
  refine ⟨v, run, ?_, by rw [eq, List.resize_length, len]⟩
  rw [eq, List.resize, len, ite_eq_left (Nat.zero_le _), List.take_of_length_le (Nat.le_max_left _ _)]
  rfl

private theorem put (s : Slice U64) (grow : Bool) :
    AddTo.store s.val grow = (if grow then alloc.vec.Vec.push ⟨s⟩ 1#u64
      else do
        let n ← feelite_decnum.payload.integer_words s
        feelite_decnum.alloc.vec.Vec.truncate alloc.alloc.Global ⟨s⟩ n) := by
  have eq : alloc.vec.Vec.from s.val s.property = ⟨s⟩ :=
    alloc.vec.Vec.ext _ _ (alloc.vec.Vec.from_val ..)
  rw [AddTo.store, dite_eq_left s.property, eq]

private def Writes (lib : Calls closure) : Prop :=
  ∀ (a b : Slice U64) (rev sub : Bool), b.val.length ≤ a.val.length →
    ∃ e undo words back carry last,
      lib.enumerate ⟨a, 0⟩ = .ok (e, undo) ∧
      lib.map e (b, rev, LimbOp.ofSub sub) = .ok (words, back) ∧
      combine lib words (LimbOp.ofSub sub) = .ok (carry, last) ∧
      let rhs := pad b.val a.val.length
      AddToWords.run sub false (if rev && sub then rhs else a.val) (if rev && sub then a.val else rhs) =
        .ok ((write e undo words back last).val, carry)

private theorem agreement (writes : Writes lib)
    (equal : ∀ a b, feelite_decnum.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq a b = .ok (decide (a = b)))
    (a : Coeff) (neg : Bool) (b : SignedWords) :
    add_to.withIter lib a neg b = AddTo.model a neg b := by
  obtain ⟨v, size, data, width⟩ := resized a b.words
  have fits : b.words.val.length ≤ v.slice.val.length := width.symm ▸ Nat.le_max_right _ _
  have deref (v : Coeff) : alloc.vec.Vec.deref v = v.slice := by
    apply Slice.ext
    simp [alloc.vec.Vec.deref]
    rfl
  simp only [add_to.withIter, AddTo.model, signed_order, deref, Std.bind_assoc]
  congr 1
  funext p
  rcases p with ⟨ord, op⟩
  obtain ⟨sub, rfl⟩ : ∃ sub, op = LimbOp.ofSub sub := by
    cases op
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  let rev := decide (ord = Ordering.lt)
  obtain ⟨e, undo, words, back, carry, last, enumCall, mapCall, loopRun, run⟩ :=
    writes v.slice b.words rev sub fits
  simp only [Std.uncurry_apply_pair, equal, lift, Std.bind_ok, size,
    alloc.vec.Vec.deref_mut, core.slice.Slice.iter_mut, enumCall]
  change (Std.bind (lib.map e (b.words, rev, LimbOp.ofSub sub)) _) = _
  rw [mapCall, Std.bind_ok, Std.uncurry_apply_pair]
  change v.slice.val = _ at data
  change v.slice.val.length = _ at width
  unfold write at run
  dsimp only at run
  rw [width, data] at run
  rw [loopRun, Std.bind_ok, Std.uncurry_apply_pair]
  unfold rev at run
  cases sub <;> cases carry <;>
    simp only [LimbOp.ofSub, Bool.false_eq_true, ↓reduceIte, AddTo.combine, Std.bind_ok,
      Std.uncurry_apply_pair, Bool.and_false, Bool.and_true] at run ⊢ <;>
    simp only [run, put, massert, Std.bind_ok, Std.uncurry_apply_pair, Std.bind_fail,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.and_false,
      Bool.and_true, Bool.false_or, Bool.true_or]
  all_goals
    congr 1
    funext a2
    congr 1
    funext empty
    cases empty <;> cases ord <;> rfl

theorem fromSlots (copied : ∀ o, lib.copied core.marker.CopyU64 o = .ok o)
    (each : Access lib) (ha : Carry) (hb : Borrow)
    (equal : ∀ a b, feelite_decnum.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq a b = .ok (decide (a = b)))
    (a : Coeff) (neg : Bool) (b : SignedWords) :
    add_to.withIter lib a neg b = AddTo.model a neg b := by
  refine agreement ?_ equal a neg b
  intro x y rev sub fits
  obtain ⟨e, undo, words, back, enumCall, mapCall, visits⟩ := each x y rev sub fits
  obtain ⟨width, same⟩ := lengths x y rev sub fits
  obtain ⟨carry, last, run, call⟩ :=
    LimbTraversal.combined (adapter lib) ha hb sub width same (reads copied x y rev sub) visits
  rw [← combine_eq] at call
  exact ⟨_, _, _, _, _, _, enumCall, mapCall, call, run⟩

def Checks.agrees : Prop :=
  ∀ {lib : Calls closure}, Contract lib → Carry → Borrow →
    (∀ a b, feelite_decnum.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq a b = .ok (decide (a = b))) →
    ∀ (a : Coeff) (neg : Bool) (b : SignedWords), add_to.withIter lib a neg b = AddTo.model a neg b

theorem agrees : Checks.agrees := by
  intro lib std ha hb equal a neg b
  refine agreement ?_ equal a neg b
  intro x y rev sub fits
  obtain ⟨carry, out, run, call⟩ := traversal std ha hb x y rev sub fits
  refine ⟨⟨⟨x, 0⟩, 0#usize⟩, fun it => it.iter, state x y rev sub 0#usize,
    fun m => m.iter, _, _, ?_, std.map _ _, call, run⟩
  simp only [std.enumerate, MappedWords.enumerate, core.iter.traits.iterator.Iterator.enumerate.default,
    Std.bind_ok]

def Checks.additionFromSlots : Prop :=
  ∀ {lib : Calls closure}, (∀ o, lib.copied core.marker.CopyU64 o = .ok o) → Access lib →
    AggregateArithmetic.Calls → SignedSumAccumulatorSpec.Addition (add_to.withIter lib)

theorem additionFromSlots : Checks.additionFromSlots := by
  intro lib copied each base
  have arithmetic := AggregateArithmetic.arithmetic base
  have cmp := AddTo.comparison arithmetic
  intro a neg b na nb ra rb
  rw [fromSlots copied each arithmetic.carry arithmetic.borrow cmp.equal]
  exact AddTo.addition arithmetic.shared arithmetic.carry arithmetic.borrow cmp a neg b na nb ra rb

def Checks.addition : Prop :=
  ∀ {lib : Calls closure}, Contract lib → AggregateArithmetic.Calls → SignedSumAccumulatorSpec.Addition (add_to.withIter lib)

theorem addition : Checks.addition := by
  intro lib std base
  exact additionFromSlots std.copied (access std) base

theorem same (arithmetic : SampleRatioLeaves.Arithmetic) : AddTo.Same :=
  fun a neg b _ _ _ _ =>
    agrees realizable arithmetic.carry arithmetic.borrow arithmetic.orderingEq a neg b

theorem operations (arithmetic : SampleRatioLeaves.Arithmetic)
    (fresh : SignedSumAccumulatorSpec.freshVector = .ok SignedSumAccumulatorSpec.empty) : SignedSumAccumulatorSpec.Operations :=
  AddTo.operations arithmetic.shared arithmetic.carry arithmetic.borrow
    (AddTo.comparison arithmetic) fresh (same arithmetic)

def Checks.operationsFromWords : Prop :=
  AggregateArithmetic.Calls → SignedSumAccumulatorSpec.freshVector = .ok SignedSumAccumulatorSpec.empty → SignedSumAccumulatorSpec.Operations

theorem operationsFromWords : Checks.operationsFromWords :=
  fun base fresh => operations (AggregateArithmetic.arithmetic base) fresh

theorem accumulated (arithmetic : SampleRatioLeaves.Arithmetic)
    (fresh : SignedSumAccumulatorSpec.freshVector = .ok SignedSumAccumulatorSpec.empty) :
    SignedSumAccumulatorSpec.Aligned ∧ SignedSumAccumulatorSpec.Compose := by
  have ops := operations arithmetic fresh
  exact ⟨SignedSumAccumulator.aligned ops, SignedSumAccumulator.statement (MeanGrouping.alignment arithmetic.shared) ops⟩

end Feelite.SignedTraversal

#print axioms Feelite.SignedTraversal.realizable
#print axioms Feelite.SignedTraversal.loop_eq
#print axioms Feelite.SignedTraversal.combine_eq
#print axioms Feelite.SignedTraversal.slots
#print axioms Feelite.SignedTraversal.access
#print axioms Feelite.SignedTraversal.fromSlots
#print axioms Feelite.SignedTraversal.traversal
#print axioms Feelite.SignedTraversal.agrees
#print axioms Feelite.SignedTraversal.additionFromSlots
#print axioms Feelite.SignedTraversal.addition
#print axioms Feelite.SignedTraversal.same
#print axioms Feelite.SignedTraversal.operations
#print axioms Feelite.SignedTraversal.operationsFromWords
#print axioms Feelite.SignedTraversal.accumulated
