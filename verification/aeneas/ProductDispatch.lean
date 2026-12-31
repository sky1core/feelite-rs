import AggregateCallDispatch
import SumDispatch
import RestatementView
import SumReader
import BoundaryFinalStatementTypes

namespace Feelite.ProductDispatch

open Aeneas Aeneas.Std
open RestatementView (stored IsNarrow WideReads)
open BoundarySpec (Span)
open OperandCall.value (Value)
open PowerBudgetExtract.eval.state (Evaluation)
open feelite.number (WideSlots)
open feelite.feelite_decnum (DecimalScale)
open StackExtract.eval.builtin_aggregate (evaluate product)

noncomputable def compute (slots : WideSlots) (xs : Slice Value) (_scale : DecimalScale)
    (span : Span) (op : Str) : BoundarySpec.SlotOutcome Value := do
  let (out, next) ← product slots xs op span
  .ok ((match out with
    | .Ok n => .Ok (.Number n)
    | .Err e => .Err e), next)

def Checks.selection : Prop :=
  ∀ (state : Evaluation) (xs : Slice Value) (span : Span) (op : Str),
    evaluate state (.Numeric .Product xs) span op =
      if xs.val.length = 0 then .ok (.Ok .Null, state)
      else SumDispatch.with_slots state (compute state.wide_slots xs state.automatic_scale span op)

theorem selection : Checks.selection := by
  intro state xs span op
  by_cases one : Slice.len xs = 1#usize <;>
    simp only [evaluate, core.slice.Slice.is_empty, SumDispatch.numericEq, reduceCtorEq, Std.bind_ok,
      one, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq, SumDispatch.with_slots, compute, Std.bind_assoc]
  all_goals
    split
    · rfl
    · refine congrArg (Std.bind _) (funext fun ⟨reply, next⟩ => ?_)
      cases reply <;> simp only [Std.uncurry_apply_pair, core.result.Result.map,
        StackExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleNumberValue,
        StackExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleNumberValue.call_once,
        StackExtract.value.Value.Number.constructor, Std.bind_ok, bind_tc_ok]

def Checks.dispatch : Prop := SumDispatch.Dispatch .Product compute

theorem dispatch : Checks.dispatch :=
  SumDispatch.dispatch_of_selection .Product compute selection

def Checks.call : Prop :=
  ∀ (state : Evaluation) (xs : Slice Value) (span : Span) (op : Str),
    xs.val.length ≠ 0 → evaluate state (.Numeric .Product xs) span op =
      SumDispatch.with_slots state (compute state.wide_slots xs state.automatic_scale span op)

theorem call : Checks.call := by
  intro state xs span op nonempty
  rw [selection, ite_eq_right nonempty]

open feelite.number (Number)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimalRef)

noncomputable abbrev projection :=
  StackExtract.eval.builtin_aggregate.product.closure.Insts.CoreOpsFunctionFnMutTupleShared3ValueOptionExactDecimalRef

noncomputable def operands (xs : Slice Value) := do
  let it ← core.slice.Slice.iter xs
  StackExtract.core.iter.traits.iterator.Iterator.filter_map.default
    (core.iter.traits.iterator.IteratorSliceIter Value) projection it ()

def OperandFor (n : Number) (ref : ExactDecimalRef) : Prop :=
  let d := (stored n).1
  ExactDecimalRef.from_wide d.coefficient d.exponent d.negative = .ok ref

def Checks.parts : Prop :=
  BoundaryFinalStatementTypes.OperandSearch → SumReader.FilterOf ExactDecimalRef →
  ∀ (s : Slice Value) (first : Number) (xs : List Number),
    SumReader.Numbers s (first :: xs) →
    (WideReads ∨ IsNarrow first ∧ ∀ n ∈ xs, IsNarrow n) →
    ∃ src rest firstRef refs, operands s = .ok src ∧
      (SumReader.reader projection).iteratorInst.next src = .ok (some firstRef, rest) ∧
      IteratorItems.Yields (SumReader.reader projection) rest refs ∧
      OperandFor first firstRef ∧ List.Forall₂ OperandFor xs refs

theorem parts : Checks.parts := by
  intro search filter s first xs numbers reads
  have project (n : Number) (read : IsNarrow n ∨ WideReads) :
      ∃ ref, projection.call_mut () (.Number n) = .ok (some ref, ()) ∧ OperandFor n ref := by
    obtain ⟨ref, run⟩ := BoundaryFinalStatementTypes.operand_returns search (stored n).1
    have fromNumber := BoundaryFinalStatementTypes.operand_of_search search n read.resolve_left
    rw [run] at fromNumber
    refine ⟨ref, ?_, run⟩
    simp only [projection, product.closure.Insts.CoreOpsFunctionFnMutTupleShared3ValueOptionExactDecimalRef,
      product.closure.Insts.CoreOpsFunctionFnMutTupleShared3ValueOptionExactDecimalRef.call_mut,
      OperandCall.value.Value.as_number, core.option.Option.map,
      product.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared5NumberExactDecimalRef,
      product.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared5NumberExactDecimalRef.call_once,
      fromNumber, Std.bind_ok, bind_tc_ok]
  have each (n : Number) (hn : n ∈ first :: xs) : IsNarrow n ∨ WideReads := by
    rcases reads with wide | ⟨head, tail⟩
    · exact .inr wide
    · exact .inl (by rcases List.mem_cons.mp hn with rfl | hn; exact head; exact tail n hn)
  obtain ⟨rel, start, stop, step⟩ := filter projection
  obtain ⟨src, made, init⟩ := start ⟨s, 0⟩
  have yields : ∀ it (i : Nat), rel ⟨s, i⟩ it → ∀ ns, s.val.drop i = ns.map Value.Number →
      (∀ n ∈ ns, n ∈ first :: xs) →
      ∃ refs, IteratorItems.Yields (SumReader.reader projection) it refs ∧ List.Forall₂ OperandFor ns refs := by
    intro it i init ns
    induction ns generalizing it i with
    | nil =>
      intro rest inside
      have ended : ¬ i < s.len.val := by
        simp only [List.map_nil, List.drop_eq_nil_iff] at rest
        simpa only [Slice.len_val, Slice.length] using Nat.not_lt.mpr rest
      exact ⟨[], stop ⟨s, i⟩ it ⟨s, i⟩ init (by simp only [core.slice.iter.IteratorSliceIter.next,
        dite_eq_right ended]), .nil⟩
    | cons n ns ih =>
      intro rest inside
      have inBounds : i < s.val.length := by
        by_contra! h
        simp [List.drop_eq_nil_iff.mpr h] at rest
      rw [List.drop_eq_getElem_cons inBounds, List.map_cons, List.cons.injEq] at rest
      have next : (core.iter.traits.iterator.IteratorSliceIter Value).next ⟨s, i⟩ =
          .ok (some (.Number n), ⟨s, i + 1⟩) := by
        have h : i < s.len.val := by rwa [Slice.len_val]
        simp only [core.slice.iter.IteratorSliceIter.next, dite_eq_left h]
        rw [← rest.1]
        rfl
      obtain ⟨ref, projected, wellFormed⟩ := project n (each n (inside n List.mem_cons_self))
      obtain ⟨tail, item, related⟩ := step _ _ _ _ _ init next projected
      obtain ⟨refs, yielded, properties⟩ :=
        ih tail (i + 1) related rest.2 (fun n hn => inside n (List.mem_cons_of_mem _ hn))
      exact ⟨ref :: refs, ⟨tail, item, yielded⟩, .cons wellFormed properties⟩
  obtain ⟨refs, yielded, properties⟩ := yields src 0 init (first :: xs) numbers (fun _ h => h)
  cases properties with
  | cons prop props =>
    obtain ⟨tail, head, items⟩ := yielded
    refine ⟨src, tail, _, _, ?_, head, items, prop, props⟩
    simp only [operands, core.slice.Slice.iter, bind_tc_ok]
    exact made

end Feelite.ProductDispatch

#print axioms Feelite.ProductDispatch.selection
#print axioms Feelite.ProductDispatch.dispatch
#print axioms Feelite.ProductDispatch.parts
#print axioms Feelite.ProductDispatch.call
