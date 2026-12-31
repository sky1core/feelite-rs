import AggregateCallDispatch
import SumArguments
import SumFinish
import SignedSumStep

namespace Feelite.SumDispatch

open Aeneas Aeneas.Std
open BoundarySpec (Span Failure SlotOutcome)
open OperandCall.value (Value)
open feelite.number (WideSlots)
open feelite.feelite_decnum (DecimalScale)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimal FixedExactError)
open BandSplitExtract.eval.builtin_aggregate (SumPurpose)
open PowerBudgetExtract.eval.state (Evaluation)
open StackExtract.eval (BuiltinArguments eval_builtin_values)
open StackExtract.eval.builtin_aggregate (evaluate)
open OutcomeCall.«syntax».names (NumericAggregate Builtin Aggregate)
open StackExtract.eval.builtin_binding (IntegerSlots validate_call)
open StackExtract.eval.builtin_aggregate (BoundAggregate prepare_terms)
open SumArguments (Backing request numericBinding)
open PowerDiagnostics (Text)
open BoundarySpec (Outcome)

noncomputable section

def function : Builtin := .Regular (.Aggregate (.Numeric .Sum))

def Transpose : Prop :=
  StackExtract.core.option.OptionResult.transpose (T := Option I64) (E := Failure) none = .ok (.Ok none)

private theorem slots (lib : Transpose) (kind : Aggregate) (span : Span) (op : Str) (xs : Slice Value) :
    IntegerSlots.bind span (.Aggregate kind) op xs = .ok (.Ok ⟨none, none⟩) := by
  unfold Transpose at lib
  simp only [IntegerSlots.bind, Std.bind_ok, core.option.Option.map,
    IntegerSlots.bind.closure.Insts.CoreOpsFunctionFnTupleOptionShared2ValueResultOptionI64EvaluationFailure.call,
    core.result.Result.Insts.CoreOpsTry.branch, lib, Std.uncurry_apply_pair]

abbrev cost (xs : Slice Value) :=
  BinaryExtract.eval.content_units (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter Value) xs

abbrev convert :=
  BinaryExtract.eval.failure.EvaluationFailure.Insts.CoreConvertFromRuntimeFailure.from

abbrev adapter :=
  StackExtract.Tuple.Insts.CoreOpsFunctionFnMutTupleShared0ValueOptionShared0Number

def terms (xs : Slice Value) : Result (alloc.vec.Vec SumGroupsSpec.Decimal) := do
  let source ← core.slice.Slice.iter xs
  let numbers ← StackExtract.core.iter.traits.iterator.Iterator.filter_map.default
    (core.iter.traits.iterator.IteratorSliceIter Value) adapter source ()
  prepare_terms
    (core.iter.traits.collect.IntoIterator.Blanket
      (StackExtract.core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator
        (core.iter.traits.iterator.IteratorSliceIter Value) adapter))
    (Slice.len xs) numbers

def kernel (values : Slice Value) (purpose : SumPurpose) (scale : DecimalScale) :
    Result (core.result.Result ExactDecimal FixedExactError) := do
  let it ← core.slice.Slice.iter values
  let iterator := core.iter.traits.iterator.IteratorSliceIter Value
  let project := StackExtract.Tuple.Insts.CoreOpsFunctionFnMutTupleShared0ValueOptionShared0Number
  let filtered ← StackExtract.core.iter.traits.iterator.Iterator.filter_map.default iterator project it ()
  StackExtract.eval.builtin_aggregate.aggregate_sum
    (StackExtract.core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator iterator project)
    (StackExtract.core.iter.adapters.filter_map.FilterMap.Insts.CoreCloneClone
      (StackExtract.core.slice.iter.Iter.Insts.CoreCloneClone Value) core.clone.CloneUnit)
    (Slice.len values) filtered purpose scale

def sum (slots : WideSlots) (values : Slice Value) (scale : DecimalScale) (span : Span) (op : Str) :
    SlotOutcome Value := do
  let r ← kernel values .Exact scale
  SumBoundary.publishSum slots span op r

def Checks.storage : Prop :=
  ∀ (scale : DecimalScale) (v : StackExtract.feelite_decnum.wide.Wide),
    SumBoundary.expandedResult .Exact scale (.Ok v) =
      (do
        let r ← StackExtract.feelite_decnum.wide.mean.store_sum v
        match r with
        | .Err .Unrepresentable => .ok (.Err .Unrepresentable)
        | .Ok d =>
          let exact ← StackExtract.aggregate_from_fixed d
          .ok (.Ok exact))

theorem storage : Checks.storage := by
  intro scale v
  rfl

open scoped Classical in
theorem numericEq (kind other : NumericAggregate) :
    StackExtract.«syntax».names.NumericAggregate.Insts.CoreCmpPartialEqNumericAggregate.eq kind other =
      .ok (if kind = other then true else false) := by
  cases kind <;> cases other <;>
    simp [StackExtract.«syntax».names.NumericAggregate.Insts.CoreCmpPartialEqNumericAggregate.eq,
      read_discriminant, NumericAggregate.read_discriminant]

def with_slots (state : Evaluation) (run : SlotOutcome Value) : Result (Outcome Value × Evaluation) := do
  let (result, slots) ← run
  .ok (result, { state with wide_slots := slots })

theorem with_slots_project (state : Evaluation) (run : SlotOutcome Value) :
    (do let (out, next) ← with_slots state run; .ok (out, next.wide_slots)) = run := by
  unfold with_slots
  rw [Std.bind_assoc]
  have project : (fun pair : Outcome Value × WideSlots => do
      let (out, next) ← .ok (pair.1, { state with wide_slots := pair.2 })
      .ok (out, next.wide_slots)) = Result.ok := by
    funext ⟨out, slots⟩
    exact bind_tc_ok _ _
  exact (congrArg (Std.bind run) project).trans (Std.bind_pure run)

theorem with_slots_state (state : Evaluation) (run : SlotOutcome Value)
    {out : Outcome Value} {next : Evaluation}
    (returned : with_slots state run = .ok (out, next)) :
    next = { state with wide_slots := next.wide_slots } := by
  obtain ⟨⟨reply, slots⟩, _, h⟩ := NumberStorageProof.bind_returned returned
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  rfl

def Checks.selection : Prop :=
  ∀ state (values : Slice Value) span op,
    evaluate state (.Numeric .Sum values) span op =
      if values.val.length = 0 then .ok (.Ok .Null, state)
      else with_slots state (sum state.wide_slots values state.automatic_scale span op)

theorem selection : Checks.selection := by
  intro state values span op
  by_cases one : Slice.len values = 1#usize <;>
    simp only [evaluate, core.slice.Slice.is_empty, numericEq, reduceCtorEq, Std.bind_ok, one,
      ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq, with_slots, sum, kernel, SumBoundary.publishSum,
      Std.bind_assoc]
  all_goals
    split
    · rfl
    · refine congrArg (Std.bind _) (funext fun it => ?_)
      refine congrArg (Std.bind _) (funext fun filtered => ?_)
      refine congrArg (Std.bind _) (funext fun result => ?_)
      cases result with
      | Ok d =>
        simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
          Std.bind_assoc, Std.bind_ok]
        refine congrArg (Std.bind _) (funext fun ⟨result, next⟩ => ?_)
        simp only [Std.uncurry_apply_pair, Std.bind_ok]
        change Std.bind
          (core.result.Result.map StackExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleNumberValue result ())
          (fun mapped => .ok (mapped, { state with wide_slots := next })) =
          .ok ((match result with | .Ok n => .Ok (.Number n) | .Err e => .Err e), { state with wide_slots := next })
        cases result <;> simp only [core.result.Result.map,
          StackExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleNumberValue,
          StackExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleNumberValue.call_once,
          StackExtract.value.Value.Number.constructor, bind_tc_eq, Std.bind_ok]
      | Err error =>
        cases error
        simp only [core.result.Result.map_err,
          evaluate.closure.Insts.CoreOpsFunctionFnOnceTupleFixedExactErrorEvaluationFailure,
          evaluate.closure.Insts.CoreOpsFunctionFnOnceTupleFixedExactErrorEvaluationFailure.call_once,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_eq, Std.bind_assoc, Std.bind_ok, Std.uncurry_apply_pair]

abbrev Calculation := WideSlots → Slice Value → DecimalScale → Span → Str → SlotOutcome Value

def account (s : Evaluation) (span : Span) (op : Str) (xs : Slice Value)
    (run : Evaluation → Result (Outcome Value × Evaluation)) :
    Result (Outcome Value × Evaluation) := do
  let units ← cost xs
  let (budget, t) ← PowerBudgetExtract.eval.account_data s span op units
  match budget with
  | .Err failure =>
    let e ← convert failure
    .ok (.Err e, t)
  | .Ok () => run t

def charge (compute : Calculation) (s : Evaluation) (span : Span) (op : Str) (xs inputs : Slice Value) :=
  account s span op xs fun state =>
    if inputs.val.length = 0 then .ok (.Ok .Null, state)
    else with_slots state (compute state.wide_slots inputs state.automatic_scale span op)

def Dispatch (kind : NumericAggregate) (compute : Calculation) : Prop :=
  PowerDiagnostics.Text → SumArguments.Backing → Transpose →
  ∀ (s : Evaluation) (span : Span) (op : Str) (args : BuiltinArguments),
    eval_builtin_values s span (.Regular (.Aggregate (.Numeric kind))) op args =
      match SumArguments.request span op args with
      | .Err e => .ok (.Err e, s)
      | .Ok xs => do
        let units ← cost args.values
        let (paid, t) ← PowerBudgetExtract.eval.account_data s span op units
        match paid with
        | .Err e =>
          let failure ← convert e
          .ok (.Err failure, t)
        | .Ok () =>
          if xs.val.length = 0 then .ok (.Ok .Null, t)
          else
            let (out, slots) ← compute t.wide_slots xs t.automatic_scale span op
            .ok (out, { t with wide_slots := slots })

theorem route {I : Type} (kind : Aggregate) (s : Evaluation) (span : Span) (op : Str)
    (args : BuiltinArguments) (accepted : Outcome I) (bound : I → BoundAggregate)
    (run : I → Evaluation → Result (Outcome Value × Evaluation)) (lib : Transpose)
    (validation : StackExtract.eval.builtin_aggregate.inputs kind span args op =
      .ok (match accepted with | .Err e => .Err e | .Ok x => .Ok (bound x)))
    (choose : ∀ x state, evaluate state (bound x) span op = run x state) :
    eval_builtin_values s span (.Regular (.Aggregate kind)) op args =
      match (generalizing := false) accepted with
      | .Err e => .ok (.Err e, s)
      | .Ok x => account s span op args.values (run x) := by
  simp only [eval_builtin_values, slots lib, validate_call, validation,
    core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
  cases accepted with
  | Err e =>
    simp only [Std.bind_ok, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  | Ok x =>
    simp only [Std.bind_ok]
    unfold account cost
    apply congrArg
    funext units
    apply congrArg
    funext pair
    rcases pair with ⟨(_ | failure), state⟩ <;>
      simp only [Std.uncurry_apply_pair,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        choose x state, convert, Std.bind_tc_eq, Std.bind_assoc, Std.bind_ok]

theorem dispatch_of_selection (kind : NumericAggregate) (compute : Calculation)
    (choose : ∀ state xs span op, evaluate state (.Numeric kind xs) span op =
      if xs.val.length = 0 then .ok (.Ok .Null, state)
      else with_slots state (compute state.wide_slots xs state.automatic_scale span op)) :
    Dispatch kind compute := by
  intro text access lib s span op args
  have actual := route (.Numeric kind) s span op args (request span op args) (.Numeric kind)
    (fun xs state => if xs.val.length = 0 then .ok (.Ok .Null, state)
      else with_slots state (compute state.wide_slots xs state.automatic_scale span op))
    lib (by rw [numericBinding text access]; cases request span op args <;> rfl)
    (fun xs state => choose state xs span op)
  rw [actual]
  cases request span op args with
  | Err _ => rfl
  | Ok xs =>
    unfold account
    apply congrArg (Std.bind _)
    funext units
    apply congrArg (Std.bind _)
    funext ⟨paid, state⟩
    cases paid with
    | Err _ => rfl
    | Ok paid =>
      cases paid
      simp only [Std.uncurry_apply_pair]
      split <;> rfl

def Checks.dispatch : Prop := Dispatch .Sum sum

theorem dispatch : Checks.dispatch := dispatch_of_selection .Sum sum selection

end
end Feelite.SumDispatch

namespace Feelite.SumDispatch

open Aeneas Aeneas.Std

def accumulatePlusI64 : Prop :=
  ∀ a b : I64,
    StackExtract.I64.Insts.Feelite_decnumFixed_exactSumSignedCoefficient.plus a b =
      (a + b : Result I64)

def accumulatePlusI128 : Prop :=
  ∀ a b : I128,
    StackExtract.I128.Insts.Feelite_decnumFixed_exactSumSignedCoefficient.plus a b =
      (a + b : Result I128)

end Feelite.SumDispatch

#print axioms Feelite.SumArguments.called
#print axioms Feelite.SumArguments.refused
#print axioms Feelite.SumArguments.binding
#print axioms Feelite.SumDispatch.selection
#print axioms Feelite.SumDispatch.storage
#print axioms Feelite.SumDispatch.dispatch
