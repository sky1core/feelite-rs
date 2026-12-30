import MeanDispatch
import ExtremaArguments

namespace Feelite.RankDispatch

open Aeneas Aeneas.Std
open BoundarySpec (Span SlotOutcome)
open OperandCall.value (Value CollectionBacking ValueLayout)
open PowerBudgetExtract.eval.state (Evaluation)
open feelite.number (WideSlots)
open feelite.feelite_decnum (DecimalScale)
open StackExtract.eval (BuiltinArguments eval_builtin_values)
open StackExtract.eval.builtin_aggregate (BoundAggregate evaluate mode number_references)
open OutcomeCall.«syntax».names (Extremum)

noncomputable section

def New : Prop :=
  ∀ b : CollectionBacking Value, StackExtract.alloc.rcs.arc.Arc.new b = .ok ⟨b⟩

def empty : Value :=
  let layout : ValueLayout := ⟨⟨1#usize, 0#usize, 0#usize⟩, 1#usize, 0#u8, 0#u8, false, none⟩
  .List ⟨⟨⟨alloc.vec.Vec.new Value, layout⟩⟩⟩

noncomputable def mostFrequent (slots : WideSlots) (xs : Slice Value) (span : Span) (op : Str) :
    SlotOutcome Value := do
  if xs.val.length = 0 then .ok (.Ok empty, slots)
  else
    let numbers ← number_references xs
    let (r, back) ← lift (alloc.vec.Vec.deref_mut numbers)
    let sorted ← StackExtract.eval.builtin_aggregate.aggregate_sort.sort r
    let out ← mode (alloc.vec.Vec.deref (back sorted)) op span
    .ok (out, slots)

def Checks.modeSelection : Prop :=
  New → ∀ slots (xs : Slice Value) (scale : DecimalScale) (span : Span) (op : Str),
    evaluate slots (.Numeric .Mode xs) scale span op = mostFrequent slots xs span op

theorem modeSelection : Checks.modeSelection := by
  intro create slots xs scale span op
  unfold New at create
  by_cases zero : xs.val.length = 0
  · simp only [evaluate, core.slice.Slice.is_empty, StackExtract.«syntax».names.NumericAggregate.Insts.CoreCmpPartialEqNumericAggregate.eq,
      read_discriminant, OutcomeCall.«syntax».names.NumericAggregate.read_discriminant, Std.bind_ok, zero, ↓reduceIte,
      decide_true, mostFrequent, StackExtract.value.ValueLayout.empty, StackExtract.value.ValueLayout.scalar,
      StackExtract.value.LayoutUse.scalar, StackExtract.value.Collection.with_layout, create,
      alloc.vec.Vec.is_empty, StackExtract.value.Kinds.EMPTY, empty]
    have size : (alloc.vec.Vec.new Value).len = 0#usize := UScalar.eq_of_val_eq rfl
    have length : (alloc.vec.Vec.new Value).length = 0 := rfl
    simp only [size, length, decide_true, eq_self, massert, ↓reduceIte, Std.bind_ok,
      show 1#usize > 0#usize by decide]
  have different : (5#isize) ≠ 4#isize := by scalar_tac
  by_cases one : Slice.len xs = 1#usize <;>
    simp only [evaluate, core.slice.Slice.is_empty, StackExtract.«syntax».names.NumericAggregate.Insts.CoreCmpPartialEqNumericAggregate.eq,
      read_discriminant, OutcomeCall.«syntax».names.NumericAggregate.read_discriminant, Std.bind_ok, one,
      ↓reduceIte, zero, decide_eq_true_eq, different, mostFrequent, lift, alloc.vec.Vec.deref_mut,
      Std.uncurry_apply_pair]


def Checks.modes : Prop :=
  PowerDiagnostics.Text → SumArguments.Backing → SumDispatch.Transpose → New →
  ∀ (s : Evaluation) (span : Span) (op : Str) (args : BuiltinArguments),
    eval_builtin_values s span (.Regular (.Aggregate (.Numeric .Mode))) op args =
      match SumArguments.request span op args with
      | .Err e => .ok (.Err e, s)
      | .Ok xs => do
        let units ← SumDispatch.cost args.values
        let (paid, next) ← PowerBudgetExtract.eval.account_data s span op units
        match paid with
        | .Err e =>
          let failure ← SumDispatch.convert e
          .ok (.Err failure, next)
        | .Ok () =>
          let (out, _) ← mostFrequent next.wide_slots xs span op
          .ok (out, next)

theorem modes : Checks.modes := by
  intro text access lib create s span op args
  have actual := SumDispatch.route (.Numeric .Mode) s span op args (SumArguments.request span op args)
    (.Numeric .Mode) (fun xs ws _ => mostFrequent ws xs span op) lib
    (by rw [SumArguments.numericBinding text access]; cases SumArguments.request span op args <;> rfl)
    (fun xs ws scale => modeSelection create ws xs scale span op)
  rw [actual]
  cases SumArguments.request span op args with
  | Err => rfl
  | Ok xs =>
    unfold SumDispatch.account
    apply congrArg (Std.bind (SumDispatch.cost args.values))
    funext units
    apply congrArg (Std.bind (PowerBudgetExtract.eval.account_data s span op units))
    funext ⟨accepted, next⟩
    cases accepted with
    | Err _ => rfl
    | Ok _ =>
      unfold mostFrequent
      split
      · simp only [Std.bind_ok, Std.uncurry_apply_pair]
      · simp only [Std.bind_assoc]
        apply congrArg (Std.bind (number_references xs))
        funext ns
        apply congrArg (Std.bind (lift (alloc.vec.Vec.deref_mut ns)))
        funext ⟨view, back⟩
        simp only [Std.bind_assoc, Std.bind_ok, Std.uncurry_apply_pair]

noncomputable def select (slots : WideSlots) (bound : BoundAggregate) (scale : DecimalScale) (span : Span) (op : Str) :
    SlotOutcome Value := do
  match bound with
  | .EmptyExtremum => .ok (.Ok .Null, slots)
  | .NumberExtremum direction first tail =>
    let n ← StackExtract.eval.builtin_aggregate.number_extremum direction first tail
    let x ← LinearExactExtract.number.Number.Insts.CoreCloneClone.clone n
    .ok (.Ok (.Number x), slots)
  | .StringExtremum direction first tail =>
    let t ← StackExtract.eval.builtin_aggregate.string_extremum direction first tail
    let x ← StackExtract.alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone
      StackExtract.Global.Insts.CoreAllocAllocatorClone t
    .ok (.Ok (.String x), slots)
  | .Numeric kind xs => evaluate slots (.Numeric kind xs) scale span op

def Checks.extrema : Prop :=
  PowerDiagnostics.Text → SumArguments.Backing → SumDispatch.Transpose → ExtremaArguments.Split →
  ∀ (direction : Extremum) (s : Evaluation) (span : Span) (op : Str) (args : BuiltinArguments),
    eval_builtin_values s span (.Regular (.Aggregate (.Extremum direction))) op args =
      match ExtremaArguments.request direction span op args with
      | .Err e => .ok (.Err e, s)
      | .Ok x => do
        let units ← SumDispatch.cost args.values
        let (paid, next) ← PowerBudgetExtract.eval.account_data s span op units
        match paid with
        | .Err e =>
          let failure ← SumDispatch.convert e
          .ok (.Err failure, next)
        | .Ok () =>
          let (out, slots) ← select next.wide_slots x next.automatic_scale span op
          .ok (out, { next with wide_slots := slots })

theorem extrema : Checks.extrema := by
  intro text access lib split direction s span op args
  have actual := SumDispatch.route (.Extremum direction) s span op args (ExtremaArguments.request direction span op args)
    id (fun x ws scale => select ws x scale span op) lib
    (by rw [ExtremaArguments.binding text access split]; cases ExtremaArguments.request direction span op args <;> rfl)
    (by intro x ws scale; cases x <;> rfl)
  rw [actual]
  cases ExtremaArguments.request direction span op args with
  | Err _ => rfl
  | Ok bound =>
    unfold SumDispatch.account
    apply congrArg (Std.bind (SumDispatch.cost args.values))
    funext units
    apply congrArg (Std.bind (PowerBudgetExtract.eval.account_data s span op units))
    funext ⟨accepted, next⟩
    cases accepted with
    | Err _ => rfl
    | Ok success =>
      cases success
      rfl

def Checks.middle : Prop :=
  SumDispatch.Dispatch .Median Feelite.MeanDispatch.median ∧
  ∀ (slots : WideSlots) (values : Slice Value) (scale : DecimalScale) (span : Span) (op : Str) high,
    values.val ≠ [] → StackExtract.eval.builtin_aggregate.median_pair values = .ok (high, none) →
    evaluate slots (.Numeric .Median values) scale span op =
      (do
        let n ← LinearExactExtract.number.Number.Insts.CoreCloneClone.clone high
        .ok (.Ok (.Number n), slots))

theorem middle : Checks.middle := by
  refine ⟨MeanDispatch.medianDispatch, ?_⟩
  intro ws values scale span op high nonempty selected
  have nonzero : values.val.length ≠ 0 := by simpa using nonempty
  have different : (3#isize) ≠ 4#isize := by scalar_tac
  by_cases one : Slice.len values = 1#usize <;>
    simp only [evaluate, core.slice.Slice.is_empty, StackExtract.«syntax».names.NumericAggregate.Insts.CoreCmpPartialEqNumericAggregate.eq,
      read_discriminant, OutcomeCall.«syntax».names.NumericAggregate.read_discriminant, Std.bind_ok,
      nonzero, one, ↓reduceIte, decide_eq_true_eq, different, selected, Std.uncurry_apply_pair]

end
end Feelite.RankDispatch

#print axioms Feelite.ExtremaArguments.binding
#print axioms Feelite.RankDispatch.modeSelection
#print axioms Feelite.RankDispatch.modes
#print axioms Feelite.RankDispatch.extrema
#print axioms Feelite.RankDispatch.middle
