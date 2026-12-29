import AggregateCallDispatch
import RestatementView
import DivisionResults
import DivisionWordSearch

namespace Feelite.SumReader

open Aeneas Aeneas.Std
open OperandCall.value (Value)
open feelite.number (Number)
open RestatementView
open StackExtract.core.iter.adapters.filter_map (FilterMap)
open core.slice.iter (Iter)
open core.iter.traits.iterator (IteratorSliceIter)
open IteratorItems (Yields)
open SumLink (decimal)

noncomputable section

abbrev Filtered := FilterMap (Iter Value) Unit
abbrev Projection (T : Type) := core.ops.function.FnMut Unit Value (Option T)
abbrev Function := Projection Number

abbrev start {T : Type} (f : Projection T) (it : Iter Value) :=
  StackExtract.core.iter.traits.iterator.Iterator.filter_map.default (IteratorSliceIter Value) f it ()

abbrev reader {T : Type} (f : Projection T) :=
  core.iter.traits.collect.IntoIterator.Blanket
    (FilterMap.Insts.CoreIterTraitsIteratorIterator (IteratorSliceIter Value) f)

def FilterOf (T : Type) : Prop :=
  ∀ f : Projection T, ∃ rel : Iter Value → Filtered → Prop,
    (∀ it, ∃ src, start f it = .ok src ∧ rel it src) ∧
    (∀ it src after, rel it src → (IteratorSliceIter Value).next it = .ok (none, after) →
      ∃ next, (reader f).iteratorInst.next src = .ok (none, next)) ∧
    (∀ it src after v n, rel it src → (IteratorSliceIter Value).next it = .ok (some v, after) →
      f.call_mut () v = .ok (some n, ()) →
      ∃ next, (reader f).iteratorInst.next src = .ok (some n, next) ∧ rel after next)

def Filter : Prop := FilterOf Number

def Numbers (s : Slice Value) (xs : List Number) : Prop :=
  s.val = xs.map Value.Number

abbrev adapter := StackExtract.Tuple.Insts.CoreOpsFunctionFnMutTupleShared0ValueOptionShared0Number

theorem map_slice {A B C I V : Type} (s : Slice A) (xs : List B) (wrap : B → A) (emit : B → C)
    (input : core.iter.traits.collect.IntoIterator V C I) (it : I) (rel : Iter A → I → Prop)
    (all : s.val = xs.map wrap) (init : rel ⟨s, 0⟩ it)
    (stop : ∀ src cur after, rel src cur → (IteratorSliceIter A).next src = .ok (none, after) →
      ∃ next, input.iteratorInst.next cur = .ok (none, next))
    (step : ∀ src cur after x, rel src cur → (IteratorSliceIter A).next src = .ok (some (wrap x), after) →
      ∃ next, input.iteratorInst.next cur = .ok (some (emit x), next) ∧ rel after next) :
    Yields input it (xs.map emit) := by
  suffices ∀ i src, s.val.drop i = xs.map wrap → rel ⟨s, i⟩ src →
      Yields input src (xs.map emit) from this 0 it all init
  clear all
  induction xs with
  | nil =>
    intro i src rest valid
    have last : ¬ i < s.len.val := by
      have h := congrArg List.length rest
      rw [List.length_drop, List.map_nil, List.length_nil] at h
      change ¬i < s.val.length
      omega
    have empty : (IteratorSliceIter A).next ⟨s, i⟩ = .ok (none, ⟨s, i⟩) := by
      simp only [core.slice.iter.IteratorSliceIter.next, dite_eq_right last]
    exact stop _ _ _ valid empty
  | cons x xs ih =>
    intro i src rest valid
    have lt : i < s.val.length := by
      have h := congrArg List.length rest
      rw [List.length_drop, List.length_map, List.length_cons] at h
      omega
    rw [List.drop_eq_getElem_cons lt, List.map_cons] at rest
    obtain ⟨head, tail⟩ := List.cons.inj rest
    have item : (IteratorSliceIter A).next ⟨s, i⟩ = .ok (some (wrap x), ⟨s, i + 1⟩) := by
      have bound : i < s.len.val := by rw [Slice.len_val]; exact lt
      rw [← head]
      simp only [core.slice.iter.IteratorSliceIter.next, dite_eq_left bound]
      rfl
    obtain ⟨next, call, keep⟩ := step _ _ _ _ valid item
    exact ⟨next, call, ih (i+1) next tail keep⟩

def Checks.read : Prop :=
  Filter → ∀ (s : Slice Value) (xs : List Number), Numbers s xs →
    ∃ src iter, start adapter ⟨s, 0⟩ = .ok src ∧
      (reader adapter).into_iter src = .ok iter ∧ Yields (reader adapter) iter xs

theorem read : Checks.read := by
  intro filter s xs all
  obtain ⟨rel, first, stop, step⟩ := filter adapter
  obtain ⟨input, made, init⟩ := first ⟨s, 0⟩
  refine ⟨input, input, made, rfl, ?_⟩
  have observed := map_slice s xs Value.Number id (reader adapter) input rel all init
    (fun it src after valid empty => stop it src after valid empty)
    (by
      intro it src after x valid item
      exact step it src after (.Number x) x valid item (by
        simp only [adapter, StackExtract.Tuple.Insts.CoreOpsFunctionFnMutTupleShared0ValueOptionShared0Number,
          StackExtract.Tuple.Insts.CoreOpsFunctionFnMutTupleShared0ValueOptionShared0Number.call_mut,
          OperandCall.value.Value.as_number, Std.bind_ok]))
  simpa only [List.map_id] using observed

noncomputable def prepare (s : Slice Value) := do
  let i ← core.slice.Slice.iter s
  let src ← start adapter i
  StackExtract.eval.builtin_aggregate.prepare_terms (reader adapter) (Slice.len s) src

def raw (xs : List Number) : SumGroupsSpec.Group := xs.map (decimal ∘ Prod.fst ∘ stored)

def Prepared : Prop :=
  ∀ (s : Slice Value) (xs : List Number), Numbers s xs →
    (WideReads ∨ ∀ n ∈ xs, IsNarrow n) →
    ∃ ys out, prepare s = .ok out ∧ SumGroupsSpec.Converted (raw xs) ys ∧
      SumGroupsSpec.Arranged ys (out.val.map decimal)

def Checks.prepared : Prop :=
  Filter → SumGroupsSpec.Padding → AggregateTerms.Sorts AggregateTerms.sortBy → Prepared

theorem prepared : Checks.prepared := by
  intro filter padding order s xs all reads
  obtain ⟨src, iter, made, iterator, yields⟩ := read filter s xs all
  have len : (Slice.len s).val = xs.length := by
    change s.val.length = _
    rw [all, List.length_map]
  have input : AggregateTerms.Reads (reader adapter) src xs := ⟨iter, iterator, yields⟩
  obtain ⟨ys, out, call, converted, arranged⟩ :=
    AggregateTerms.prepare_with_padding padding order input (Slice.len s) len reads
  refine ⟨ys, out, ?_, ?_, ?_⟩
  · simpa only [prepare, core.slice.Slice.iter, bind_tc_eq, Std.bind_ok, made] using call
  · exact converted
  · simpa only [show decimal = id from rfl, List.map_id] using arranged

theorem padding (search : SliceSearch.LastIndex DivisionWordSearch.find)
    (zeros : @DecimalNormalization.TrailingZerosContract NormalizeExtractedBridge.exactPrimitives)
    (distance : ∀ a b, ∃ c, feelite_decnum.core.num.I64.abs_diff a b = .ok c ∧
      c.val = (a.val - b.val).natAbs)
    (widen : ∀ n, ∃ v, feelite_decnum.I64.Insts.CoreConvertFromU32.from n = .ok v ∧
      v.val = (n.val : Int)) :
    SumGroupsSpec.Padding :=
  ⟨DivisionResults.padding (DivisionWordSearch.premise search) zeros, distance, widen⟩

def Checks.preparedFromWords : Prop :=
  Filter → SliceSearch.LastIndex DivisionWordSearch.find →
  @DecimalNormalization.TrailingZerosContract NormalizeExtractedBridge.exactPrimitives →
  (∀ a b, ∃ c, feelite_decnum.core.num.I64.abs_diff a b = .ok c ∧
    c.val = (a.val - b.val).natAbs) →
  (∀ n, ∃ v, feelite_decnum.I64.Insts.CoreConvertFromU32.from n = .ok v ∧ v.val = (n.val : Int)) →
  AggregateTerms.Sorts AggregateTerms.sortBy → Prepared

theorem preparedFromWords : Checks.preparedFromWords :=
  fun filter search zeros distance widen order =>
    prepared filter (padding search zeros distance widen) order

end
end Feelite.SumReader
