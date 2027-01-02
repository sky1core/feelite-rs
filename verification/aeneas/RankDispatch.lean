import MeanDispatch
import ExtremaArguments

namespace Feelite.RankDispatch

open Aeneas Aeneas.Std
open BoundarySpec (Span Outcome)
open OperandCall.value (Value CollectionBacking ValueLayout)
open PowerBudgetExtract.eval.state (Evaluation)
open StackExtract.eval (BuiltinArguments eval_builtin_values)
open StackExtract.eval.builtin_aggregate (BoundAggregate evaluate mode number_references)
open OutcomeCall.«syntax».names (Extremum)

noncomputable section

def New : Prop :=
  ∀ b : CollectionBacking Value, StackExtract.alloc.rcs.arc.Arc.new b = .ok ⟨b⟩

def empty : Value :=
  let layout : ValueLayout := ⟨⟨1#usize, 0#usize⟩, 1#usize, 0#u8, 0#u8, false, none⟩
  .List ⟨⟨⟨alloc.vec.Vec.new Value, layout⟩⟩⟩

noncomputable def mostFrequent (state : Evaluation) (xs : Slice Value) (span : Span) (op : Str) :
    Result (Outcome Value × Evaluation) := do
  if xs.val.length = 0 then StackExtract.eval.state.Evaluation.list state span op (.new Value)
  else
    let numbers ← number_references xs
    let (r, back) ← lift (alloc.vec.Vec.deref_mut numbers)
    let sorted ← StackExtract.eval.builtin_aggregate.aggregate_sort.sort r
    mode state (alloc.vec.Vec.deref (back sorted)) op span

def Checks.modeSelection : Prop :=
  ∀ state (xs : Slice Value) span op,
    evaluate state (.Numeric .Mode xs) span op = mostFrequent state xs span op

theorem modeSelection : Checks.modeSelection := by
  intro state xs span op
  by_cases zero : xs.val.length = 0
  · simp only [evaluate, core.slice.Slice.is_empty, zero, decide_true,
      SumDispatch.numericEq, Std.bind_ok, ↓reduceIte, mostFrequent]
  by_cases one : Slice.len xs = 1#usize <;>
    simp only [evaluate, core.slice.Slice.is_empty, zero, one, SumDispatch.numericEq,
      reduceCtorEq, Std.bind_ok, Bool.false_eq_true, decide_eq_true_eq, ↓reduceIte, mostFrequent,
      lift, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]

def Checks.modes : Prop :=
  PowerDiagnostics.Text → SumArguments.Backing → SumDispatch.Transpose →
  ∀ (s : Evaluation) (span : Span) (op : Str) (args : BuiltinArguments),
    eval_builtin_values s span (.Regular (.Aggregate (.Numeric .Mode))) op args =
      match (generalizing := false) SumArguments.request span op args with
      | .Err e => .ok (.Err e, s)
      | .Ok none => SumDispatch.account s span op args.values (fun state => .ok (.Ok .Null, state))
      | .Ok (some xs) => SumDispatch.account s span op args.values (fun state => mostFrequent state xs span op)

theorem modes : Checks.modes := by
  intro text access lib s span op args
  have actual := SumDispatch.route (.Numeric .Mode) s span op args (SumArguments.request span op args)
    (.Numeric .Mode) (fun xs state => mostFrequent state xs span op) lib
    (by rw [SumArguments.numericBinding text access]; cases SumArguments.request span op args <;> rfl)
    (fun xs state => modeSelection state xs span op)
  rw [actual]
  cases SumArguments.request span op args with
  | Err _ => rfl
  | Ok chosen => cases chosen <;> rfl

noncomputable def select (state : Evaluation) (bound : BoundAggregate) (span : Span) (op : Str) :
    Result (Outcome Value × Evaluation) := do
  match bound with
  | .EmptyExtremum => .ok (.Ok .Null, state)
  | .NumberExtremum direction first tail =>
    let n ← StackExtract.eval.builtin_aggregate.number_extremum direction first tail
    let x ← LinearExactExtract.number.Number.Insts.CoreCloneClone.clone n
    .ok (.Ok (.Number x), state)
  | .StringExtremum direction first tail =>
    let t ← StackExtract.eval.builtin_aggregate.string_extremum direction first tail
    let x ← StackExtract.alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone
      StackExtract.Global.Insts.CoreAllocAllocatorClone t
    .ok (.Ok (.String x), state)
  | .Numeric kind xs => evaluate state (.Numeric kind xs) span op

def Checks.extrema : Prop :=
  PowerDiagnostics.Text → SumArguments.Backing → SumDispatch.Transpose → ExtremaArguments.Split →
  ∀ (direction : Extremum) (s : Evaluation) (span : Span) (op : Str) (args : BuiltinArguments),
    eval_builtin_values s span (.Regular (.Aggregate (.Extremum direction))) op args =
      match (generalizing := false) ExtremaArguments.request direction span op args with
      | .Err e => .ok (.Err e, s)
      | .Ok none => SumDispatch.account s span op args.values (fun state => .ok (.Ok .Null, state))
      | .Ok (some x) => SumDispatch.account s span op args.values (fun state => select state x span op)

theorem extrema : Checks.extrema := by
  intro text access lib split direction s span op args
  have actual := SumDispatch.route (.Extremum direction) s span op args (ExtremaArguments.request direction span op args)
    id (fun x state => select state x span op) lib
    (by
      rw [ExtremaArguments.binding text access split]
      cases ExtremaArguments.request direction span op args with
      | Err _ => rfl
      | Ok chosen => cases chosen <;> rfl)
    (by intro x state; cases x <;> rfl)
  rw [actual]
  cases ExtremaArguments.request direction span op args with
  | Err _ => rfl
  | Ok chosen => cases chosen <;> rfl

def Checks.middle : Prop :=
  SumDispatch.Dispatch .Median MeanDispatch.median ∧ MeanDispatch.middle_selectionOdd

theorem middle : Checks.middle := ⟨MeanDispatch.medianDispatch, MeanDispatch.middle_selectionOdd_holds⟩

end
end Feelite.RankDispatch

#print axioms Feelite.ExtremaArguments.binding
#print axioms Feelite.RankDispatch.modeSelection
#print axioms Feelite.RankDispatch.modes
#print axioms Feelite.RankDispatch.extrema
#print axioms Feelite.RankDispatch.middle
