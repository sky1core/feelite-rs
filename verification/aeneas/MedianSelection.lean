import AggregateRestatement
import IteratorOrder
import NormalizeReference.CoreWorld.NumberContractDefinitions
import AggregateDigitStreamSpec
import DivisionProof
import SliceSearch
import DivisionNumberMagnitude
import NumberParts
import MedianComparator

namespace Feelite.MedianPair

open Aeneas Aeneas.Std RestatementView AggregateRestatement
open feelite.number (Number)
open RootCall.value (Value)
open RootCall.eval.builtin_aggregate (median_pair)
open DecimalStorage (Fits)

abbrev ExactRef := feelite.feelite_decnum.fixed_exact.normalized.ExactDecimalRef
abbrev DecimalKey := RootCall.feelite_decnum.fixed_exact.median.DecimalOrderKey
abbrev ValueIter := core.slice.iter.Iter Value
abbrev OperandMap := core.iter.adapters.map.Map ValueIter
  RootCall.eval.builtin_aggregate.median_pair.closure

noncomputable abbrev operandFn :=
  RootCall.eval.builtin_aggregate.median_pair.closure.Insts.CoreOpsFunctionFnMutTupleShared1ValueExactDecimalRef

noncomputable abbrev operandIter := RootCall.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
  (core.iter.traits.iterator.IteratorSliceIter Value) operandFn

def SliceIterClone : Prop :=
  ∀ it : ValueIter, RootCall.core.slice.iter.Iter.Insts.CoreCloneClone.clone it = .ok it

def MapCreate : Prop :=
  ∀ it : ValueIter,
    RootCall.core.iter.traits.iterator.Iterator.map.default
      (core.iter.traits.iterator.IteratorSliceIter Value) operandFn it () =
      .ok (⟨it, ()⟩ : OperandMap)

def MapClone : Prop :=
  ∀ it : OperandMap,
    RootCall.core.iter.adapters.map.Map.Insts.CoreCloneClone.clone
      (RootCall.core.slice.iter.Iter.Insts.CoreCloneClone Value)
      RootCall.eval.builtin_aggregate.median_pair.closure.Insts.CoreCloneClone it =
      (do
        let iter ← RootCall.core.slice.iter.Iter.Insts.CoreCloneClone.clone it.iter
        let f ← RootCall.eval.builtin_aggregate.median_pair.closure.Insts.CoreCloneClone.clone it.f
        .ok ⟨iter, f⟩)

def MapNext : Prop :=
  ∀ it : OperandMap, operandIter.next it =
    (do
      let (item, iter) ← (core.iter.traits.iterator.IteratorSliceIter Value).next it.iter
      match item with
      | none => .ok (none, ⟨iter, it.f⟩)
      | some v =>
        let (out, f) ← operandFn.call_mut it.f v
        .ok (some out, ⟨iter, f⟩))

def TupleCmpFor {K : Type} (ord : core.cmp.Ord K) : Prop :=
  ∀ (a b : K × Usize), (RootCall.Pair.Insts.CoreCmpOrd ord core.cmp.OrdUsize).cmp a b =
    (do
      let first ← ord.cmp a.1 b.1
      match first with
      | .eq => core.cmp.OrdUsize.cmp a.2 b.2
      | .lt => .ok .lt
      | .gt => .ok .gt)

noncomputable abbrev decimalOrd := RootCall.feelite_decnum.fixed_exact.median.DecimalOrderKey.Insts.CoreCmpOrd

def TupleCmp : Prop :=
  TupleCmpFor core.cmp.OrdI64 ∧ TupleCmpFor core.cmp.OrdI128 ∧ TupleCmpFor decimalOrd

def TuplePartialCmpFor {K : Type} (ord : core.cmp.Ord K) : Prop :=
  ∀ (a b : K × Usize),
    (RootCall.Pair.Insts.CoreCmpOrd ord core.cmp.OrdUsize).partialOrdInst.partial_cmp a b =
      (do
        let first ← ord.partialOrdInst.partial_cmp a.1 b.1
        match first with
        | some .eq => core.cmp.OrdUsize.partialOrdInst.partial_cmp a.2 b.2
        | other => .ok other)

def TuplePartialCmp : Prop :=
  TuplePartialCmpFor core.cmp.OrdI64 ∧ TuplePartialCmpFor core.cmp.OrdI128 ∧
    TuplePartialCmpFor decimalOrd

def EqAgrees {K : Type} (p : core.cmp.PartialOrd K K) : Prop :=
  ∀ a b r, p.partial_cmp a b = .ok r → p.partialEqInst.eq a b = .ok (decide (r = some .eq))

def TupleEqFor {K : Type} (ord : core.cmp.Ord K) : Prop :=
  let key := ord.partialOrdInst
  let index := core.cmp.OrdUsize.partialOrdInst
  EqAgrees key → EqAgrees index →
  ∀ (a b : K × Usize) r,
    (RootCall.Pair.Insts.CoreCmpOrd ord core.cmp.OrdUsize).partialOrdInst.partial_cmp a b = .ok r →
    RootCall.Pair.Insts.CoreCmpPartialEqPair.eq key.partialEqInst index.partialEqInst a b =
      .ok (decide (r = some .eq))

def TupleEq : Prop :=
  TupleEqFor core.cmp.OrdI64 ∧ TupleEqFor core.cmp.OrdI128 ∧ TupleEqFor decimalOrd

def OrdAgreesAt {K : Type} (ord : core.cmp.Ord K) (a b : K) (o : Ordering) : Prop :=
  ord.cmp a b = .ok o ∧
  ord.partialOrdInst.partial_cmp a b = .ok (some o) ∧
  ord.partialOrdInst.lt a b = .ok (decide (o = .lt)) ∧
  ord.partialOrdInst.le a b = .ok (decide (o ≠ .gt)) ∧
  ord.partialOrdInst.gt a b = .ok (decide (o = .gt)) ∧
  ord.partialOrdInst.ge a b = .ok (decide (o ≠ .lt)) ∧
  ord.partialOrdInst.partialEqInst.eq a b = .ok (decide (o = .eq)) ∧
  ord.partialOrdInst.partialEqInst.ne a b = .ok (decide (o ≠ .eq)) ∧
  ord.eqInst.partialEqInst.eq a b = .ok (decide (o = .eq)) ∧
  ord.eqInst.partialEqInst.ne a b = .ok (decide (o ≠ .eq))

def SelectNthFor {K : Type} (ord : core.cmp.Ord K) : Prop :=
  ∀ (key : K × Usize → ℚ × Nat) (xs : Slice (K × Usize)) (i : Usize),
    i.val < xs.val.length →
    (∀ a ∈ xs.val, ∀ b ∈ xs.val, OrdAgreesAt (RootCall.Pair.Insts.CoreCmpOrd ord core.cmp.OrdUsize) a b
      (compare (key a).1 (key b).1 |>.then (compare (key a).2 (key b).2))) →
    ∃ before pivot after back,
      RootCall.core.slice.Slice.select_nth_unstable (RootCall.Pair.Insts.CoreCmpOrd ord core.cmp.OrdUsize) xs i =
        .ok ((before, pivot, after), back) ∧
      (before.val ++ pivot :: after.val).Perm xs.val ∧ before.val.length = i.val ∧
      (back (before, pivot, after)).val = before.val ++ pivot :: after.val ∧
      (∀ a ∈ before.val, (key a).1 < (key pivot).1 ∨ (key a).1 = (key pivot).1 ∧ (key a).2 ≤ (key pivot).2) ∧
      (∀ a ∈ after.val, (key pivot).1 < (key a).1 ∨ (key pivot).1 = (key a).1 ∧ (key pivot).2 ≤ (key a).2)

def SelectNth : Prop :=
  SelectNthFor core.cmp.OrdI64 ∧ SelectNthFor core.cmp.OrdI128 ∧ SelectNthFor decimalOrd

def LeftMaxFor {K : Type} (ord : core.cmp.Ord K) : Prop :=
  let pairOrd := RootCall.Pair.Insts.CoreCmpOrd ord core.cmp.OrdUsize
  let refOrd := feelite.Shared0A.Insts.CoreCmpOrd pairOrd
  (∀ a b, refOrd.cmp a b = pairOrd.cmp a b) ∧
  ∀ (key : K × Usize → ℚ × Nat) (xs : Slice (K × Usize)),
    (∀ a ∈ xs.val, ∀ b ∈ xs.val, OrdAgreesAt refOrd a b
      (compare (key a).1 (key b).1 |>.then (compare (key a).2 (key b).2))) →
    ∀ it, core.slice.Slice.iter xs = .ok it →
    ∃ out, RootCall.core.iter.traits.iterator.Iterator.max.default
      (core.iter.traits.iterator.IteratorSliceIter (K × Usize)) refOrd it = .ok out ∧
      match out with
      | none => xs.val = []
      | some m =>
        ∃ before after, xs.val = before ++ m :: after ∧
          (∀ a ∈ before, (key a).1 < (key m).1 ∨
            (key a).1 = (key m).1 ∧ (key a).2 ≤ (key m).2) ∧
          (∀ a ∈ after, (key a).1 < (key m).1 ∨
            (key a).1 = (key m).1 ∧ (key a).2 < (key m).2)

def LeftMax : Prop :=
  LeftMaxFor core.cmp.OrdI64 ∧ LeftMaxFor core.cmp.OrdI128 ∧ LeftMaxFor decimalOrd

def OperandSearch : Prop :=
  ∀ xs : Slice U64,
    let predicate := feelite.feelite_decnum.payload.integer_words.closure.Insts.CoreOpsFunctionFnMutTupleShared1U64Bool
    let call := feelite.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition
      predicate
      (feelite.core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT U64)
      (feelite.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U64)
      ⟨xs, 0⟩ ()
    ∃ pos rest, call = .ok (pos, rest) ∧
      pos.map (fun i => i.val) = (xs.val.zipIdx.reverse.find? (fun (w, _) => w != 0#u64)).map Prod.snd

structure DecimalKeyContracts : Prop where
  absDiff : ∀ a b : I64, ∃ d, feelite_decnum.core.num.I64.abs_diff a b = .ok d ∧ d.val = (a.val - b.val).natAbs
  mulAdd : AggregateDigitStreamSpec.MulAdd feelite_decnum.core.num.U64.carrying_mul_add
  firstMut : feelite.Feelite.ExactComparisonPremiseModels.FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut
  cmp : IteratorOrder.IteratorCmpPremise @feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default
  orderingEq : ∀ a b, RootCall.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq a b = .ok (a == b)

structure SelectionContracts : Prop where
  create : MapCreate
  sliceClone : SliceIterClone
  clone : MapClone
  next : MapNext
  search : OperandSearch
  tuple : TupleCmp
  tuplePartial : TuplePartialCmp
  tupleEq : TupleEq
  decimalKey : DecimalKeyContracts
  select : SelectNth

def referenceValue (x : ExactRef) : ℚ :=
  (if x.negative then -1 else 1) *
    (IteratorOrder.wordsValue x.coefficient.val : ℚ) * (10 : ℚ)^x.exponent.val

def DecimalKeyOrder : Prop :=
  DecimalKeyContracts →
  ∀ a b : DecimalKey, a.coefficient.val.length ≤ 4 → b.coefficient.val.length ≤ 4 →
    (∀ w, a.coefficient.val.getLast? = some w → w.val ≠ 0) →
    (∀ w, b.coefficient.val.getLast? = some w → w.val ≠ 0) →
    decimalOrd.cmp a b = .ok (compare (referenceValue a) (referenceValue b))

def OperandsPreserve : Prop :=
  MapCreate → MapNext → OperandSearch →
  ∀ (xs : Slice Value) (ns : List Number),
    NumericSlice xs ns → (WideReads ∨ ∀ n ∈ ns, IsNarrow n) →
    ∃ it refs,
      RootCall.core.iter.traits.iterator.Iterator.map.default
        (core.iter.traits.iterator.IteratorSliceIter Value) operandFn ⟨xs, 0⟩ () = .ok it ∧
      IteratorOrder.Exhausts operandIter it refs ∧
      refs.map referenceValue = (ns.map stored).map toRational ∧
      (∀ x ∈ refs, x.coefficient.val.length ≤ 4 ∧
        ∀ w, x.coefficient.val.getLast? = some w → w.val ≠ 0)

def ScalarKeyOrder : Prop :=
  (∀ a b : I64, core.cmp.OrdI64.cmp a b = .ok (compare a.val b.val)) ∧
  (∀ a b : I128, core.cmp.OrdI128.cmp a b = .ok (compare a.val b.val)) ∧
  (∀ a b : Usize, core.cmp.OrdUsize.cmp a b = .ok (compare a.val b.val))

def BuildsKeysFor {K : Type} (keyInst : RootCall.feelite_decnum.fixed_exact.median.MedianKey K)
    (keyValue : I64 → K → ℚ) (width : feelite_decnum.fixed_exact.normalized.Width) : Prop :=
  ∀ (it : OperandMap) (refs : List ExactRef) (count : Usize) alignment,
    IteratorOrder.Exhausts operandIter it refs → count.val = refs.length →
    RootCall.feelite_decnum.fixed_exact.sum.Alignment.inspect operandIter it = .ok alignment →
    alignment.width 0#u32 = .ok width →
    (∀ x ∈ refs, x.coefficient.val.length ≤ 4 ∧
      ∀ w, x.coefficient.val.getLast? = some w → w.val ≠ 0) →
    ∃ entries,
      RootCall.feelite_decnum.fixed_exact.median.middle_positions_loop keyInst operandIter it
        alignment.minimum (alloc.vec.Vec.with_capacity (K × Usize) count) = .ok entries ∧
      entries.val.map (fun (k, i) => (keyValue alignment.minimum k, i.val)) =
        (refs.map referenceValue).zipIdx

def BuildsKeys : Prop :=
  BuildsKeysFor (RootCall.feelite_decnum.fixed_exact.median.MedianKey.Blanket
    RootCall.I64.Insts.Feelite_decnumFixed_exactSumSignedCoefficient)
    (fun e k => (k.val : ℚ) * (10 : ℚ)^e.val) .Word ∧
  BuildsKeysFor (RootCall.feelite_decnum.fixed_exact.median.MedianKey.Blanket
    RootCall.I128.Insts.Feelite_decnumFixed_exactSumSignedCoefficient)
    (fun e k => (k.val : ℚ) * (10 : ℚ)^e.val) .DoubleWord ∧
  BuildsKeysFor RootCall.feelite_decnum.fixed_exact.median.DecimalOrderKey.Insts.Feelite_decnumFixed_exactMedianMedianKey
    (fun _ => referenceValue) .EightWords

noncomputable def lower : Slice Value → Usize → Result Number :=
  RootCall.eval.builtin_aggregate.median_pair.closure_1.Insts.CoreOpsFunctionFnTupleUsizeShared1Number.call

def Lower (get : Slice Value → Usize → Result Number) : Prop :=
  ∀ (xs : Slice Value) (ns : List Number) (middle i : Usize) (n : Number),
    NumericSlice xs ns → i.val + 1 = middle.val →
    ns[i.val]? = some n → get xs i = .ok n

private theorem number_at (xs : Slice Value) (ns : List Number)
    (i : Usize) (n : Number) (layout : NumericSlice xs ns) (found : ns[i.val]? = some n) :
    lower xs i = .ok n := by
  have item : Slice.index_usize xs i = .ok (.Number n) := by
    unfold NumericSlice at layout
    rw [Slice.index_usize, Slice.getElem?_Usize_eq, layout, List.getElem?_map, found]
    rfl
  simp only [lower, RootCall.eval.builtin_aggregate.median_pair.closure_1.Insts.CoreOpsFunctionFnTupleUsizeShared1Number.call, item, Std.bind_ok,
    RootCall.value.Value.as_number, core.option.Option.expect, Result.ofOption]

theorem lower_valid : Lower lower := by
  intro xs ns _ i n layout _ found
  exact number_at xs ns i n layout found


abbrev Balanced := @AggregateRestatement.Balanced

def val (n : Number) : ℚ := toRational (stored n)

def selectAlreadyOrdered : Prop :=
  SelectionContracts →
  ∀ (xs : Slice Value) (ns : List Number) (vs : List StoredValue),
    NumericSlice xs ns → 0 < ns.length → vs = ns.map stored →
    PositionOrder vs (List.range ns.length) →
    (ns.length % 2 = 0 → LeftMax) →
    (WideReads ∨ ∀ n ∈ ns, IsNarrow n) →
    ∃ high low, median_pair xs = .ok (high, low) ∧ Balanced ns high low

end Feelite.MedianPair

namespace Feelite.AggregateCalls

open Aeneas Aeneas.Std RestatementView AggregateRestatement

theorem lower_eq :
  ∀ (xs : Slice RootCall.value.Value) (i : Usize),
    RootCall.eval.builtin_aggregate.median_pair.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeShared1Number.call_once xs i =
      MedianPair.lower xs i := by
  intro xs i
  open RootCall.eval.builtin_aggregate.median_pair.closure_1.Insts in
  unfold CoreOpsFunctionFnOnceTupleUsizeShared1Number.call_once
    CoreOpsFunctionFnMutTupleUsizeShared1Number.call_mut MedianPair.lower
  rw [Std.bind_assoc]
  simp only [Std.bind_ok, Std.uncurry_apply_pair, Std.bind_pure]

theorem lookup : MedianPair.Lower MedianPair.lower := MedianPair.lower_valid

end Feelite.AggregateCalls

namespace Feelite.MedianPair

open Aeneas Aeneas.Std
open RootCall.feelite_decnum.fixed_exact.median
open Feelite.IteratorOrder (Exhausts)

private theorem collect_keys {K : Type}
    (key : MedianKey K) (keyValue : K → ℚ) (minimum : I64)
    (it : OperandMap) (refs : List ExactRef) (entries : alloc.vec.Vec (K × Usize))
    (next : Exhausts operandIter it refs)
    (room : entries.val.length + refs.length ≤ Usize.max)
    (build : ∀ x ∈ refs, ∃ k, key.from_operand x minimum = .ok k ∧ keyValue k = referenceValue x) :
    ∃ out, middle_positions_loop key operandIter it minimum entries = .ok out ∧
      out.val.map (fun (k, i) => (keyValue k, i.val)) =
        entries.val.map (fun (k, i) => (keyValue k, i.val)) ++
          (refs.map referenceValue).zipIdx entries.val.length ∧
      ∀ e ∈ out.val, e ∈ entries.val ∨ ∃ x ∈ refs, key.from_operand x minimum = .ok e.1 := by
  induction refs generalizing it entries with
  | nil =>
    obtain ⟨_, done⟩ := next
    refine ⟨entries, ?_, by simp, fun _ mem => .inl mem⟩
    rw [middle_positions_loop, loop.eq_1]
    simp only [middle_positions_loop.body] at done ⊢
    simp only [done, Std.bind_ok, Std.uncurry_apply_pair]
  | cons x xs ih =>
    obtain ⟨tail, step, rest⟩ := next
    obtain ⟨k, made, value⟩ := build x List.mem_cons_self
    obtain ⟨grown, push, data⟩ :=
      DivisionProof.checked (alloc.vec.Vec.push_spec entries (k, entries.len) (by simp at room; omega))
    have length : grown.val.length = entries.val.length + 1 := by
      simp [data]
    obtain ⟨out, run, post, source⟩ :=
      ih tail grown rest (by rw [length]; simp at room; omega)
        (fun z hz => build z (List.mem_cons_of_mem x hz))
    refine ⟨out, ?_, ?_, ?_⟩
    · rw [middle_positions_loop, loop.eq_1]
      simp only [middle_positions_loop.body] at step ⊢
      simp only [step, Std.bind_ok, made, push, Std.uncurry_apply_pair]
      exact run
    · rw [post, length, data]
      simp [value, List.append_assoc, alloc.vec.Vec.len]
    · intro entry mem
      rcases source entry mem with h | ⟨z, hz, made⟩
      · rw [data, List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact .inl h
        · exact .inr ⟨x, List.mem_cons_self, made⟩
      · exact .inr ⟨z, List.mem_cons_of_mem _ hz, made⟩

theorem builds_decimal_keys :
    BuildsKeysFor DecimalOrderKey.Insts.Feelite_decnumFixed_exactMedianMedianKey
      (fun _ => referenceValue) .EightWords := by
  intro it refs count alignment next size _ _ _
  let entries := alloc.vec.Vec.with_capacity (DecimalKey × Usize) count
  have empty : entries.val = [] := by simp [entries, alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
  obtain ⟨out, run, post, _⟩ := collect_keys
    DecimalOrderKey.Insts.Feelite_decnumFixed_exactMedianMedianKey referenceValue alignment.minimum
    it refs entries next (by simpa [empty, ← size] using (by scalar_tac : count.val ≤ Usize.max))
    (fun x _ => ⟨x, rfl, rfl⟩)
  exact ⟨out, run, by simpa [empty] using post⟩


end Feelite.MedianPair
namespace Feelite.MedianPair

open Aeneas Aeneas.Std RestatementView AggregateRestatement
open feelite.number (Number)
open RootCall.value (Value)
open Feelite.IteratorOrder (Exhausts wordsValue)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimalRef)

private theorem find_nonzero (test : U64 → Bool) (xs : List U64) (i : Option Usize)
    (last : SliceSearch.Last test xs i) :
    (xs.zipIdx.reverse.find? (fun (w, _) => test w)).map Prod.snd = i.map (·.val) := by
  have empty (ws : List U64) (k : Nat) (h : ∀ w ∈ ws, test w = false) :
      (ws.zipIdx k).reverse.find? (fun (w, _) => test w) = none := by
    apply List.find?_eq_none.mpr
    intro a ha
    change test a.1 ≠ true
    rw [h a.1 (by simpa using List.mem_map_of_mem (f := Prod.fst) (List.mem_reverse.mp ha))]
    decide
  cases i with
  | none => rw [empty xs 0 last]; rfl
  | some i =>
    obtain ⟨before, w, after, shape, index, hit, zeros⟩ := last
    rw [shape, List.zipIdx_append, List.zipIdx_cons, List.reverse_append,
      List.reverse_cons, List.append_assoc, List.find?_append, empty after _ zeros]
    simp [hit, index, List.find?_append]

private theorem operand_words (search : OperandSearch) (s : Slice U64) (e : I64) (neg : Bool) :
    ∃ o : ExactRef, ExactDecimalRef.from_words s e neg = .ok o ∧
      o.exponent = e ∧ o.negative = neg ∧ o.coefficient.val.length ≤ s.val.length ∧
      wordsValue o.coefficient.val = wordsValue s.val ∧
      (∀ w, o.coefficient.val.getLast? = some w → w.val ≠ 0) := by
  obtain ⟨i, rest, model, last, _⟩ :=
    SliceSearch.walk (· != 0#u64) SliceSearch.val_zero_iff_bne_false
      SliceSearch.nonzeroFromBack_walks s
  obtain ⟨pos, cursor, call, found⟩ := search s
  have eq : pos = i := by
    have same := found.trans (find_nonzero _ _ _ last)
    cases pos <;> cases i <;> simp at same ⊢
    exact UScalar.eq_of_val_eq same
  subst pos
  let finish (x : Option Usize) : Result Usize :=
    match x with | none => .ok 0#usize | some j => j + 1#usize
  obtain ⟨u, run, len, zeros, top⟩ :=
    SliceSearch.nonzeroFromBack_used finish rfl (fun _ _ => rfl) s (Nat.le_refl _)
  have size : feelite.feelite_decnum.payload.integer_words s = .ok u := by
    unfold feelite.feelite_decnum.payload.integer_words
    simp only [core.slice.Slice.iter, Std.bind_ok, call, Std.uncurry_apply_pair]
    simp only [model, Std.bind_ok] at run
    cases i <;> exact run
  obtain ⟨coeff, read, layout, _⟩ := DivisionProof.checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨u⟩ s len)
  rw [List.slice_zero_j] at layout
  have trim (ws : List U64) (k : Nat) : wordsValue (ws ++ List.replicate k 0#u64) = wordsValue ws := by
    induction ws with
    | nil => induction k with
      | zero => rfl
      | succ k ih => simp only [List.nil_append, List.replicate_succ, wordsValue, List.foldr_cons] at ih ⊢; rw [ih]; rfl
    | cons w ws ih => simp only [List.cons_append, wordsValue, List.foldr_cons] at ih ⊢; rw [ih]
  refine ⟨⟨coeff, e, neg⟩, ?_, rfl, rfl, by simp [layout], ?_, by simpa [layout] using top⟩
  · unfold ExactDecimalRef.from_words
    rw [size, Std.bind_ok]
    change Std.bind (core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨u⟩ s) _ = _
    rw [read, Std.bind_ok]
  · rw [layout]
    conv_rhs => rw [← List.take_append_drop u.val s.val, zeros, trim]

private theorem read_operand (search : OperandSearch) (n : Number) (reads : WideReads ∨ IsNarrow n) :
    ∃ x, operandFn.call_mut () (.Number n) = .ok (x, ()) ∧
      referenceValue x = toRational (stored n) ∧
      x.coefficient.val.length ≤ 4 ∧ (∀ w, x.coefficient.val.getLast? = some w → w.val ≠ 0) := by
  have closure : operandFn.call_mut () (.Number n) =
      Std.bind (feelite.number.Number.exact_operand_ref n) fun x => .ok (x, ()) := by
    simp only [
      RootCall.eval.builtin_aggregate.median_pair.closure.Insts.CoreOpsFunctionFnMutTupleShared1ValueExactDecimalRef.call_mut,
      RootCall.value.Value.as_number, core.option.Option.expect, Result.ofOption, Std.bind_ok]
  rw [closure]
  clear closure
  cases n with
  | Narrow n =>
    let e := core.convert.num.FromI64I32.from n.exponent
    let neg := narrowNegative n.flags
    obtain ⟨x, run, exp, sign, bound, value, top⟩ := operand_words search n.coefficient.to_slice e neg
    have exponent : e = ⟨BitVec.ofInt 64 n.exponent.val⟩ := by
      apply IScalar.eq_of_val_eq
      rw [core.convert.num.FromI64I32.from_val_eq]
      exact (I64.ofInt_val_eq (x := n.exponent.val) (by scalar_tac)).symm
    have flags : feelite.number.NarrowFlags.negative n.flags = .ok neg := by
      cases h : n.flags <;> simp [h, neg, narrowNegative, feelite.number.NarrowFlags.negative]
    refine ⟨x, ?_, ?_, by simpa [n.coefficient.property] using bound.trans (by
      rw [Array.val_to_slice, n.coefficient.property]; decide), top⟩
    · simp only [feelite.number.Number.exact_operand_ref, Std.lift, Std.bind_ok, flags,
        ExactDecimalRef.from_narrow, ← show e = core.convert.num.FromI64I32.from n.exponent from rfl, run]
    · have padded : coefficientValue (stored (.Narrow n)).1 = wordsValue n.coefficient.val := by
        change wordsValue (Array.make 4#usize (n.coefficient.val ++ [0#u64, 0#u64])).val = _
        rw [Array.make_val _ _ (by simp [n.coefficient.property])]
        generalize n.coefficient.val = ws
        induction ws with
        | nil => rfl
        | cons w ws ih => simp only [List.cons_append, wordsValue, List.foldr_cons] at ih ⊢; rw [ih]
      rw [Array.val_to_slice] at value
      simp only [referenceValue, toRational, RestatementView.value, value, padded, sign, exp, exponent]
      rfl
  | Wide p =>
    have read := (reads.resolve_right (by simp [IsNarrow])) p
    let d := p.val.numeric
    obtain ⟨x, run, exp, sign, bound, value, top⟩ := operand_words search d.coefficient.to_slice d.exponent d.negative
    rw [Array.val_to_slice, d.coefficient.property] at bound
    refine ⟨x, ?_, ?_, bound, top⟩
    · unfold feelite.number.Number.exact_operand_ref
      change Std.bind (Std.bind (deref p) _) _ = _
      simp only [read, Std.bind_ok, feelite.feelite_decnum.fixed_exact.normalized.FixedExactDecimal.as_operand,
        ExactDecimalRef.from_wide, Std.lift, ← show d = p.val.numeric from rfl, run]
    · rw [Array.val_to_slice] at value
      simp only [referenceValue, value, exp, sign]
      rfl

theorem operands_preserve : OperandsPreserve := by
  intro create next search xs ns numeric reads
  have all : ∀ n ∈ ns, ∃ x, operandFn.call_mut () (.Number n) = .ok (x, ()) ∧
      referenceValue x = toRational (stored n) ∧
      x.coefficient.val.length ≤ 4 ∧ (∀ w, x.coefficient.val.getLast? = some w → w.val ≠ 0) :=
    fun n hn => read_operand search n (reads.imp_right fun h => h n hn)
  suffices ∀ (i : Nat), xs.val.drop i = ns.map Value.Number →
      ∃ refs, Exhausts operandIter ⟨⟨xs, i⟩, ()⟩ refs ∧
        refs.map referenceValue = (ns.map stored).map toRational ∧
        (∀ x ∈ refs, x.coefficient.val.length ≤ 4 ∧
          ∀ w, x.coefficient.val.getLast? = some w → w.val ≠ 0) by
    obtain ⟨refs, run, values, widths⟩ := this 0 numeric
    exact ⟨⟨⟨xs, 0⟩, ()⟩, refs, create _, run, values, widths⟩
  clear numeric reads
  induction ns with
  | nil =>
    intro i layout
    have last : ¬ i < xs.len.val := by
      have h := congrArg List.length layout
      simp at h ⊢
      omega
    refine ⟨[], ⟨⟨⟨xs, i⟩, ()⟩, ?_⟩, by simp, by simp⟩
    rw [next]
    simp only [core.slice.iter.IteratorSliceIter.next,
      dite_eq_right last]
    simp only [Std.bind_ok, Std.uncurry_apply_pair]
  | cons n ns ih =>
    intro i layout
    have lt : i < xs.val.length := by
      have h := congrArg List.length layout
      simp at h
      omega
    rw [List.drop_eq_getElem_cons lt, List.map_cons] at layout
    obtain ⟨head, tail⟩ := List.cons.inj layout
    obtain ⟨x, call, value, length, top⟩ := all n (by simp)
    obtain ⟨refs, steps, values, widths⟩ := ih (fun n h => all n (by simp [h])) (i + 1) tail
    have item : (core.iter.traits.iterator.IteratorSliceIter Value).next ⟨xs, i⟩ =
        .ok (some (.Number n), ⟨xs, i + 1⟩) := by
      have bound : i < xs.len.val := by rwa [Slice.len_val]
      rw [← head]
      simp only [core.slice.iter.IteratorSliceIter.next,
        dite_eq_left bound]
      rfl
    refine ⟨x :: refs, ⟨_, ?_, steps⟩, by simp [value, values], ?_⟩
    · rw [next]
      change core.slice.iter.IteratorSliceIter.next ⟨xs, i⟩ = _ at item
      change RootCall.eval.builtin_aggregate.median_pair.closure.Insts.CoreOpsFunctionFnMutTupleShared1ValueExactDecimalRef.call_mut
        () (Value.Number n) = _ at call
      change (do
        let (v, it) ← core.slice.iter.IteratorSliceIter.next ⟨xs, i⟩
        match v with
        | none => .ok (none, (⟨it, ()⟩ : OperandMap))
        | some v => do
          let (out, f) ← RootCall.eval.builtin_aggregate.median_pair.closure.Insts.CoreOpsFunctionFnMutTupleShared1ValueExactDecimalRef.call_mut () v
          .ok (some out, (⟨it, f⟩ : OperandMap))) = _
      simp only [item, call, bind_tc_ok]
    · simpa only [List.forall_mem_cons] using And.intro ⟨length, top⟩ widths

end Feelite.MedianPair

namespace Feelite.MedianPair

open Aeneas Aeneas.Std
open RootCall.feelite_decnum.fixed_exact.median
open Feelite.IteratorOrder (Exhausts)

def KeyLE (a b : ℚ × Nat) : Prop :=
  a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 ≤ b.2

theorem partition_positions {K : Type} (key : MedianKey K) (keyValue : K × Usize → ℚ × Nat)
    (it : OperandMap) (count : Usize) (min : I64) (entries : alloc.vec.Vec (K × Usize))
    (collected : middle_positions_loop key operandIter it min
      (alloc.vec.Vec.with_capacity (K × Usize) count) = .ok entries)
    (positive : 0 < entries.val.length)
    (nth : SelectNthFor key.corecmpOrdInst)
    (ordered : ∀ a ∈ entries.val, ∀ b ∈ entries.val,
      OrdAgreesAt (RootCall.Pair.Insts.CoreCmpOrd key.corecmpOrdInst core.cmp.OrdUsize) a b
        (compare (keyValue a).1 (keyValue b).1 |>.then (compare (keyValue a).2 (keyValue b).2)))
    (last : entries.val.length % 2 = 0 → LeftMaxFor key.corecmpOrdInst)
    (refOrdered : entries.val.length % 2 = 0 → ∀ a ∈ entries.val, ∀ b ∈ entries.val,
      OrdAgreesAt (feelite.Shared0A.Insts.CoreCmpOrd
        (RootCall.Pair.Insts.CoreCmpOrd key.corecmpOrdInst core.cmp.OrdUsize)) a b
        (compare (keyValue a).1 (keyValue b).1 |>.then (compare (keyValue a).2 (keyValue b).2))) :
    ∃ before pivot after low,
      middle_positions key operandIter it count min = .ok ⟨pivot.2, low.map Prod.snd⟩ ∧
      (before ++ pivot :: after).Perm entries.val ∧ before.length = entries.val.length / 2 ∧
      (∀ a ∈ before, KeyLE (keyValue a) (keyValue pivot)) ∧
      (∀ a ∈ after, KeyLE (keyValue pivot) (keyValue a)) ∧
      (match low with
       | none => entries.val.length % 2 = 1
       | some x => entries.val.length % 2 = 0 ∧ x ∈ before ∧
          ∀ a ∈ before, KeyLE (keyValue a) (keyValue x)) := by
  obtain ⟨mid, div, index⟩ := DivisionProof.checked
    (Usize.div_spec entries.len (y := 2#usize) (by decide))
  change mid.val = entries.val.length / 2 at index
  obtain ⟨before, pivot, after, back, partition, perm, length, _, lhs, rhs⟩ :=
    nth keyValue entries.slice mid (by change mid.val < entries.val.length; omega) ordered
  have parity : core.num.Usize.is_multiple_of entries.len 2#usize =
      .ok (decide (entries.val.length % 2 = 0)) := by
    simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of]
    rfl
  rcases pivot with ⟨k, u⟩
  simp only [middle_positions, collected, Std.bind_ok, div, parity, Std.lift,
    alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair, partition, decide_eq_true_eq]
  by_cases even : entries.val.length % 2 = 0
  · rw [ite_eq_left even]
    have mem_left {a : K × Usize} (ha : a ∈ before.val) : a ∈ entries.val :=
      perm.mem_iff.mp (List.mem_append_left _ ha)
    obtain ⟨out, run, result⟩ := (last even).2 keyValue before
      (fun a ha b hb => refOrdered even a (mem_left ha) b (mem_left hb)) ⟨before, 0⟩ rfl
    cases out with
    | none =>
      have empty : before.val = [] := result
      rw [empty, List.length_nil, index] at length
      omega
    | some x =>
      obtain ⟨pre, post, layout, pre_le, post_lt⟩ := result
      refine ⟨before.val, (k,u), after.val, some x, ?_, perm, length.trans index, lhs, rhs, even, ?_, ?_⟩
      · simp only [core.slice.Slice.iter, Std.bind_ok, run, core.option.Option.map,
          middle_positions.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PairKUsizeUsize.call_once,
          Option.map_some]
        cases x
        simp [Std.bind_ok, bind_tc_ok]
      · simp [layout]
      · intro a ha
        rw [layout, List.mem_append, List.mem_cons] at ha
        rcases ha with ha | rfl | ha
        · exact pre_le _ ha
        · exact Or.inr ⟨rfl, le_rfl⟩
        · exact (post_lt _ ha).imp_right fun h => ⟨h.1, h.2.le⟩
  · rw [ite_eq_right even]
    exact ⟨before.val, (k,u), after.val, none, rfl, perm, length.trans index, lhs, rhs, by omega⟩

end Feelite.MedianPair

namespace Feelite.MedianPair

open AggregateRestatement (Balanced)

theorem balanced_partition {E : Type} (le : E → E → Bool)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, le a b || le b a)
    (before after : List E) (pivot : E) (low : Option E)
    (localLeft : ∀ a ∈ before, le a pivot) (localRight : ∀ a ∈ after, le pivot a)
    (position : before.length = (before.length + 1 + after.length) / 2)
    (lower : match low with
      | none => (before.length + 1 + after.length) % 2 = 1
      | some x => (before.length + 1 + after.length) % 2 = 0 ∧ x ∈ before ∧
          ∀ a ∈ before, le a x) :
    ∃ sorted : List E, sorted.Perm (before ++ pivot :: after) ∧
      sorted.Pairwise (fun a b => le a b) ∧ Balanced sorted pivot low := by
  let upper := after.mergeSort le
  have pUpper : upper.Perm after := List.mergeSort_perm _ _
  have right_sorted : (pivot :: upper).Pairwise (fun a b => le a b) := by
    exact List.pairwise_cons.mpr
      ⟨fun b hb => localRight _ (pUpper.mem_iff.mp hb), List.pairwise_mergeSort trans total _⟩
  cases low with
  | none =>
    let left := before.mergeSort le
    have pLeft : left.Perm before := List.mergeSort_perm _ _
    refine ⟨left ++ pivot :: upper, pLeft.append (pUpper.cons pivot), ?_, left, upper, ?_, by simp⟩
    · apply List.pairwise_append.mpr
      refine ⟨List.pairwise_mergeSort trans total _, right_sorted, ?_⟩
      intro a ha b hb
      have leftPivot := localLeft _ (pLeft.mem_iff.mp ha)
      rcases List.mem_cons.mp hb with rfl | hb
      · exact leftPivot
      · exact trans _ _ _ leftPivot (localRight _ (pUpper.mem_iff.mp hb))
    · have leftLen := pLeft.length_eq
      have rightLen := pUpper.length_eq
      omega
  | some x =>
    obtain ⟨parity, mem, max⟩ := lower
    obtain ⟨pre, post, shape⟩ := List.mem_iff_append.mp mem
    let left := (pre ++ post).mergeSort le
    have pLeft : left.Perm (pre ++ post) := List.mergeSort_perm _ _
    have move : (left ++ [x]).Perm before := by
      rw [shape]
      apply (pLeft.append_right [x]).trans
      rw [List.append_assoc]
      apply List.Perm.append_left
      exact List.perm_append_comm
    have left_sorted : (left ++ [x]).Pairwise (fun a b => le a b) := by
      apply List.pairwise_append.mpr
      refine ⟨List.pairwise_mergeSort trans total _, by simp, ?_⟩
      intro a ha b hb
      obtain rfl := List.mem_singleton.mp hb
      exact max a (move.mem_iff.mp (List.mem_append_left _ ha))
    refine ⟨(left ++ [x]) ++ pivot :: upper, move.append (pUpper.cons pivot), ?_, left, upper, ?_, ?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨left_sorted, right_sorted, ?_⟩
      intro a ha b hb
      have leftPivot := localLeft _ (move.mem_iff.mp ha)
      rcases List.mem_cons.mp hb with rfl | hb
      · exact leftPivot
      · exact trans _ _ _ leftPivot (localRight _ (pUpper.mem_iff.mp hb))
    · have leftLen := move.length_eq
      have rightLen := pUpper.length_eq
      simp at leftLen
      omega
    · rfl

end Feelite.MedianPair

namespace Feelite.MedianPair

open Aeneas Aeneas.Std

theorem tuple_agrees {K : Type} (ord : core.cmp.Ord K)
    (cmp : TupleCmpFor ord) (partialCmp : TuplePartialCmpFor ord) (equal : TupleEqFor ord)
    (eqKey : EqAgrees ord.partialOrdInst) (eqIndex : EqAgrees core.cmp.OrdUsize.partialOrdInst)
    (eqFields : ord.eqInst.partialEqInst = ord.partialOrdInst.partialEqInst)
    (a b : K × Usize) (first index : Ordering)
    (keyCmp : ord.cmp a.1 b.1 = .ok first)
    (keyPartial : ord.partialOrdInst.partial_cmp a.1 b.1 = .ok (some first))
    (indexCmp : core.cmp.OrdUsize.cmp a.2 b.2 = .ok index)
    (indexPartial : core.cmp.OrdUsize.partialOrdInst.partial_cmp a.2 b.2 = .ok (some index)) :
    OrdAgreesAt (RootCall.Pair.Insts.CoreCmpOrd ord core.cmp.OrdUsize) a b (first.then index) := by
  let o := first.then index
  let pair := RootCall.Pair.Insts.CoreCmpOrd ord core.cmp.OrdUsize
  have cmpRun : pair.cmp a b = .ok o := by
    rw [cmp a b]
    cases first <;> simp only [keyCmp, o, Ordering.then, Std.bind_ok]
    exact indexCmp
  have partialRun : pair.partialOrdInst.partial_cmp a b = .ok (some o) := by
    rw [partialCmp a b]
    cases first <;> simp only [keyPartial, o, Ordering.then, Std.bind_ok]
    exact indexPartial
  have eqRun : pair.partialOrdInst.partialEqInst.eq a b = .ok (decide (o = .eq)) := by
    simpa only [Option.some.injEq] using equal eqKey eqIndex a b (some o) partialRun
  have traitEq : pair.eqInst.partialEqInst = pair.partialOrdInst.partialEqInst := by
    change RootCall.Pair.Insts.CoreCmpPartialEqPair ord.eqInst.partialEqInst _ =
      RootCall.Pair.Insts.CoreCmpPartialEqPair ord.partialOrdInst.partialEqInst _
    rw [eqFields]
  change OrdAgreesAt pair a b o
  unfold OrdAgreesAt
  refine ⟨cmpRun, partialRun, ?_, ?_, ?_, ?_, eqRun, ?_, ?_, ?_⟩
  · change core.cmp.PartialOrd.lt.default pair.partialOrdInst.partial_cmp a b = _
    cases ho : o <;> simp [ho, core.cmp.PartialOrd.lt.default, core.cmp.PartialOrd.lt_body, partialRun]
  · change core.cmp.PartialOrd.le.default pair.partialOrdInst.partial_cmp a b = _
    cases ho : o <;> simp [ho, core.cmp.PartialOrd.le.default, core.cmp.PartialOrd.le_body, partialRun]
  · change core.cmp.PartialOrd.gt.default pair.partialOrdInst.partial_cmp a b = _
    cases ho : o <;> simp [ho, core.cmp.PartialOrd.gt.default, core.cmp.PartialOrd.gt_body, partialRun]
  · change core.cmp.PartialOrd.ge.default pair.partialOrdInst.partial_cmp a b = _
    cases ho : o <;> simp [ho, core.cmp.PartialOrd.ge.default, core.cmp.PartialOrd.ge_body, partialRun]
  · change core.cmp.PartialEq.ne.default pair.partialOrdInst.partialEqInst.eq a b = _
    rw [core.cmp.PartialEq.ne.default, eqRun]
    cases o <;> simp [bind_tc_ok]
  · rw [traitEq, eqRun]
  · rw [traitEq]
    change core.cmp.PartialEq.ne.default pair.partialOrdInst.partialEqInst.eq a b = _
    rw [core.cmp.PartialEq.ne.default, eqRun]
    cases o <;> simp [bind_tc_ok]

theorem reference_agrees {K : Type} (ord : core.cmp.Ord K)
    (forward : ∀ a b, feelite.Shared0A.Insts.CoreCmpOrd.cmp ord a b = ord.cmp a b)
    (a b : K) (o : Ordering) (pair : OrdAgreesAt ord a b o) :
    OrdAgreesAt (feelite.Shared0A.Insts.CoreCmpOrd ord) a b o := by
  obtain ⟨cmp, partialCmp, lt, le, gt, ge, eq, ne, eq₂, ne₂⟩ := pair
  exact ⟨(forward a b).trans cmp, partialCmp, lt, le, gt, ge, eq, ne, eq₂, ne₂⟩

end Feelite.MedianPair

namespace Feelite.MedianPair

open Aeneas Aeneas.Std feelite_decnum
open NumberCompareTarget (coefficientValue)
open DivisionNumberMagnitude (comparisonSign signedMagnitude exact_order)
open private coefficientValue_nonzero_of_mem from NumberParts

private theorem zero_iff_empty (x : ExactRef)
    (top : ∀ w, x.coefficient.val.getLast? = some w → w.val ≠ 0) :
    x.coefficient.val.length = 0 ↔ coefficientValue x.coefficient.val = 0 := by
  constructor
  · intro empty
    rw [List.eq_nil_of_length_eq_zero empty]
    rfl
  · intro zero
    by_contra nonempty
    have h : x.coefficient.val ≠ [] := fun empty => nonempty (by simp [empty])
    let w := x.coefficient.val.getLast h
    exact coefficientValue_nonzero_of_mem (List.getLast_mem h)
      (top w (List.getLast?_eq_some_getLast h)) zero

private theorem reference_at (x : ExactRef) (q : ℤ) (le : q ≤ x.exponent.val) :
    referenceValue x =
      (signedMagnitude x.negative (coefficientValue x.coefficient.val *
        10 ^ (x.exponent.val - q).toNat) : ℚ) * 10 ^ q := by
  have powers : (10 : ℚ) ^ x.exponent.val = (10 : ℚ) ^ (x.exponent.val - q).toNat * 10 ^ q := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr le),
      ← zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0), sub_add_cancel]
  have coeff : IteratorOrder.wordsValue x.coefficient.val = coefficientValue x.coefficient.val := rfl
  cases h : x.negative <;>
    simp [referenceValue, signedMagnitude, h, coeff, powers, mul_assoc]

private theorem common_scale (a b : ℤ) (q : ℤ) :
    compare (Int.sign (a - b)) 0 = compare ((a : ℚ) * 10 ^ q) ((b : ℚ) * 10 ^ q) := by
  have pos : 0 < (10 : ℚ) ^ q := by positivity
  rcases lt_trichotomy a b with lt | rfl | gt
  · rw [Int.sign_eq_neg_one_of_neg (sub_neg.mpr lt),
      compare_lt_iff_lt.mpr (mul_lt_mul_of_pos_right (by exact_mod_cast lt) pos)]
    decide
  · simp
  · rw [Int.sign_eq_one_of_pos (sub_pos.mpr gt),
      compare_gt_iff_gt.mpr (mul_lt_mul_of_pos_right (by exact_mod_cast gt) pos)]
    decide

theorem decimal_key_order : DecimalKeyOrder := by
  intro contracts a b wa wb ha hb
  obtain ⟨o, run, hv⟩ := exact_order ⟨contracts.mulAdd, contracts.firstMut, contracts.cmp, contracts.absDiff⟩ a b wa wb (zero_iff_empty a ha) (zero_iff_empty b hb)
  have cmp : decimalOrd.cmp a b = .ok (compare o.val 0) := by
    simp only [RootCall.feelite_decnum.fixed_exact.median.DecimalOrderKey.Insts.CoreCmpOrd.cmp, run, Std.bind_ok]
    rfl
  let q := min a.exponent.val b.exponent.val
  rw [cmp, hv, reference_at a q (min_le_left ..), reference_at b q (min_le_right ..)]
  exact congrArg Result.ok (common_scale _ _ q)

end Feelite.MedianPair

namespace Feelite.MedianPair

open Aeneas Aeneas.Std AggregateRestatement
open RootCall.value (Value)
open RootCall.eval.builtin_aggregate (median_pair)
open RootCall.feelite_decnum.fixed_exact.median (MedianPositions median_positions)
open feelite.number (Number)

theorem clone_operands (sliceClone : SliceIterClone) (clone : MapClone) (it : OperandMap) :
    (RootCall.core.iter.adapters.map.Map.Insts.CoreCloneClone
      (RootCall.core.slice.iter.Iter.Insts.CoreCloneClone Value)
      RootCall.eval.builtin_aggregate.median_pair.closure.Insts.CoreCloneClone).clone it = .ok it := by
  change RootCall.core.iter.adapters.map.Map.Insts.CoreCloneClone.clone
    (RootCall.core.slice.iter.Iter.Insts.CoreCloneClone Value)
    RootCall.eval.builtin_aggregate.median_pair.closure.Insts.CoreCloneClone it = _
  rw [clone it]
  have f : RootCall.eval.builtin_aggregate.median_pair.closure.Insts.CoreCloneClone.clone it.f
      = .ok it.f := by cases it.f; rfl
  have iter := sliceClone it.iter
  simp only [iter, f, Std.bind_ok]

theorem median_pair_of_positions (create : MapCreate) (xs : Slice Value) (ns : List Number)
    (numeric : NumericSlice xs ns) (mp : MedianPositions) (high : Number) (low : Option Number)
    (position : median_positions operandIter (RootCall.core.iter.adapters.map.Map.Insts.CoreCloneClone
      (RootCall.core.slice.iter.Iter.Insts.CoreCloneClone Value)
      RootCall.eval.builtin_aggregate.median_pair.closure.Insts.CoreCloneClone)
      ⟨⟨xs, 0⟩, ()⟩ xs.len = .ok mp)
    (highAt : ns[mp.higher.val]? = some high)
    (lowAt : match mp.lower, low with
      | none, none => True
      | some i, some n => ns[i.val]? = some n
      | _, _ => False) :
    median_pair xs = .ok (high, low) := by
  have highRun := number_at xs ns mp.higher high numeric highAt
  unfold median_pair
  simp only [core.slice.Slice.iter, Std.bind_ok]
  have made := create (⟨xs, 0⟩ : ValueIter)
  rw [made, Std.bind_ok, position, Std.bind_ok]
  change Std.bind (lower xs mp.higher) _ = _
  rw [highRun, Std.bind_ok]
  cases lowerIndex : mp.lower <;> cases low <;> simp only [lowerIndex] at lowAt ⊢
  · simp only [core.option.Option.map, Std.bind_ok]
  · rename_i i n
    have call := (Feelite.AggregateCalls.lower_eq xs i).trans (number_at xs ns i n numeric lowAt)
    simp [core.option.Option.map, call, Std.bind_ok, bind_tc_ok]

end Feelite.MedianPair

#print axioms Feelite.MedianPair.lower_valid
#print axioms Feelite.AggregateCalls.lower_eq
#print axioms Feelite.AggregateCalls.lookup
#print axioms Feelite.MedianPair.operands_preserve
#print axioms Feelite.MedianPair.builds_decimal_keys
#print axioms Feelite.MedianPair.decimal_key_order
