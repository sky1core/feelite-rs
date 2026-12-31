import AggregateCallDispatch
import BoundarySpec
import SumArguments
import SumDispatch
import SumFinish
import RestatementView
import AggregateTerms

namespace Feelite.MeanDispatch

noncomputable section

open Aeneas Aeneas.Std
open AggregateTerms (Denominator)
open StackExtract.eval (BuiltinArguments eval_builtin_values)
open StackExtract.eval.builtin_aggregate (inputs evaluate median_pair BoundAggregate)
open OutcomeCall.syntax.names (NumericAggregate)
open feelite.feelite_decnum (DecimalScale)
open feelite.number (WideSlots)
open OperandCall.value (Value)
open BoundarySpec (Span)
open PowerBudgetExtract.eval.state (Evaluation)

def emptyMedian : Prop :=
  ∀ (state : Evaluation) (values : Slice Value) (span : Span) (op : Str),
    values.val = [] →
    evaluate state (.Numeric .Median values) span op = .ok (.Ok .Null, state)

def middle_selectionOdd : Prop :=
  ∀ (state : Evaluation) (values : Slice Value) (span : Span) (op : Str) high,
    values.val ≠ [] → median_pair values = .ok (high, none) →
    evaluate state (.Numeric .Median values) span op =
      (do
        let n ← LinearExactExtract.number.Number.Insts.CoreCloneClone.clone high
        .ok (.Ok (.Number n), state))

noncomputable def medianEvenKernel (low high : feelite.number.Number) (scale : DecimalScale) :
    Result (core.result.Result feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal
      feelite.feelite_decnum.fixed_exact.normalized.FixedExactError) := do
  let it ← BinaryExtract.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
    (Array.make 2#usize [low, high])
  let n ← StackExtract.core.num.nonzero.NonZeroU64NonZeroU64Inner.MIN
  let two ← StackExtract.core.num.nonzero.NonZeroU64NonZeroU64Inner.saturating_add n 1#u64
  StackExtract.eval.builtin_aggregate.aggregate_sum
    (BinaryExtract.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator
      feelite.number.Number 2#usize)
    (StackExtract.core.array.iter.IntoIter.Insts.CoreCloneClone 2#usize
      (StackExtract.Shared0T.Insts.CoreCloneClone feelite.number.Number))
    2#usize it (.Rounded two) scale

def middle_selectionEven : Prop :=
  ∀ state (values : Slice Value) span op high low,
    values.val ≠ [] → median_pair values = .ok (high, some low) →
    evaluate state (.Numeric .Median values) span op =
      SumDispatch.with_slots state (do
        let r ← medianEvenKernel low high state.automatic_scale
        SumBoundary.publishSum state.wide_slots span op r)

noncomputable def median (slots : WideSlots) (values : Slice Value) (scale : DecimalScale)
    (span : Span) (op : Str) : BoundarySpec.SlotOutcome Value := do
  let (high, low) ← median_pair values
  match low with
  | none =>
    let n ← LinearExactExtract.number.Number.Insts.CoreCloneClone.clone high
    .ok (.Ok (.Number n), slots)
  | some low =>
    let r ← medianEvenKernel low high scale
    SumBoundary.publishSum slots span op r

def Selected (kind : NumericAggregate)
    (calculate : WideSlots → Slice Value → DecimalScale → Span → Str → BoundarySpec.SlotOutcome Value) : Prop :=
  ∀ state (values : Slice Value) span op,
    evaluate state (.Numeric kind values) span op =
      if values.val.length = 0 then .ok (.Ok .Null, state) else SumDispatch.with_slots state (calculate state.wide_slots values state.automatic_scale span op)

noncomputable def count (k : U64) : Result MeanQuotientRunSpec.Divisor := do
  let n ← StackExtract.core.num.nonzero.NonZeroU64NonZeroU64Inner.MIN
  StackExtract.core.num.nonzero.NonZeroU64NonZeroU64Inner.saturating_add n k

noncomputable def divisor (values : Slice Value) : Result MeanQuotientRunSpec.Divisor := do
  let len ← Slice.len values - 1#usize
  count (UScalar.cast .U64 len)

def Increment : Prop :=
  ∃ one, StackExtract.core.num.nonzero.NonZeroU64NonZeroU64Inner.MIN = .ok one ∧
    ∀ k : U64, k.val < U64.max →
      ∃ n, StackExtract.core.num.nonzero.NonZeroU64NonZeroU64Inner.saturating_add one k = .ok n ∧
        AggregateTerms.Denominator n (k.val + 1)

noncomputable def kernelMean (values : Slice Value) (scale : DecimalScale) := do
  let n ← divisor values
  SumDispatch.kernel values (.Rounded n) scale

noncomputable def mean (slots : WideSlots) (values : Slice Value) (scale : DecimalScale)
    (span : Span) (op : Str) : BoundarySpec.SlotOutcome Value := do
  let r ← kernelMean values scale
  SumBoundary.publishSum slots span op r

def Dispatch (kind : NumericAggregate) (compute : SumDispatch.Calculation) : Prop :=
  PowerDiagnostics.Text → SumArguments.Backing → SumDispatch.Transpose →
  ∀ (s : Evaluation) (span : Span) (op : Str) (args : BuiltinArguments),
    eval_builtin_values s span (.Regular (.Aggregate (.Numeric kind))) op args =
      match SumArguments.request span op args with
      | .Err e => .ok (.Err e, s)
      | .Ok none => SumDispatch.account s span op args.values (fun state => .ok (.Ok .Null, state))
      | .Ok (some xs) => do
        let units ← SumDispatch.cost args.values
        let (paid, t) ← PowerBudgetExtract.eval.account_data s span op units
        match paid with
        | .Err e =>
          let failure ← SumDispatch.convert e
          .ok (.Err failure, t)
        | .Ok () =>
          if xs.val.length = 0 then .ok (.Ok .Null, t)
          else
            let (out, slots) ← compute t.wide_slots xs t.automatic_scale span op
            .ok (out, { t with wide_slots := slots })

private theorem publish_mapped (state : Evaluation) (span : Span) (op : Str)
    (result : core.result.Result feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal
      feelite.feelite_decnum.fixed_exact.normalized.FixedExactError) :
    (do
      let r ← core.result.Result.map_err
        evaluate.closure.Insts.CoreOpsFunctionFnOnceTupleFixedExactErrorEvaluationFailure
        result (span, op)
      let branch ← core.result.Result.Insts.CoreOpsTry.branch r
      match branch with
      | .Continue value =>
        let (stored, next) ← feelite.eval.numeric.store_exact state.wide_slots span op value
        let value ← core.result.Result.map StackExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleNumberValue stored ()
        .ok (value, { state with wide_slots := next })
      | .Break residual =>
        let rejected ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Value (core.convert.FromSame _) residual
        .ok (rejected, state)) =
      SumDispatch.with_slots state (SumBoundary.publishSum state.wide_slots span op result) := by
  simp only [SumDispatch.with_slots, SumBoundary.publishSum]
  cases result with
  | Ok d =>
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      Std.bind_ok, Std.bind_assoc]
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

theorem emptyMedian_holds : emptyMedian := by
  intro state xs span op empty
  have notOne : Slice.len xs ≠ 1#usize := by
    intro h
    have len := congrArg UScalar.val h
    simp [empty] at len
  simp [evaluate, core.slice.Slice.is_empty, empty, notOne, SumDispatch.numericEq, Std.bind_ok]

def Checks.average : Prop :=
  ∀ state (values : Slice Value) span op,
    evaluate state (.Numeric .Mean values) span op =
      if values.val.length = 0 then .ok (.Ok .Null, state) else SumDispatch.with_slots state (mean state.wide_slots values state.automatic_scale span op)

theorem average : Checks.average := by
  intro state xs span op
  by_cases one : Slice.len xs = 1#usize <;>
    simp only [evaluate, core.slice.Slice.is_empty, SumDispatch.numericEq, reduceCtorEq, Std.bind_ok,
      one, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq, mean, kernelMean, divisor, count,
      SumDispatch.kernel, SumDispatch.with_slots, lift, Std.bind_assoc]
  all_goals
    split
    · rfl
    · simp only [Std.bind_tc_eq, Std.bind_assoc]
      iterate 6 refine congrArg (Std.bind _) (funext fun _ => ?_)
      exact publish_mapped state span op _

def Checks.middle_selection : Prop := Selected .Median median

theorem middle_selection : Checks.middle_selection := by
  intro state xs span op
  by_cases one : Slice.len xs = 1#usize <;>
    simp only [evaluate, core.slice.Slice.is_empty, SumDispatch.numericEq, reduceCtorEq, Std.bind_ok,
      one, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq, median, SumDispatch.with_slots, Std.bind_assoc]
  all_goals
    split
    · rfl
    · refine congrArg (Std.bind _) (funext fun ⟨high, low⟩ => ?_)
      cases low with
      | none =>
        simp only [Std.bind_assoc, Std.bind_ok, Std.uncurry_apply_pair]
      | some low =>
        simp only [medianEvenKernel, Std.uncurry_apply_pair, Std.bind_assoc]
        iterate 4 refine congrArg (Std.bind _) (funext fun _ => ?_)
        exact publish_mapped state span op _

theorem middle_selectionOdd_holds : middle_selectionOdd := by
  intro state xs span op high nonempty picked
  rw [middle_selection state xs span op]
  have length : xs.val.length ≠ 0 := by simpa using nonempty
  simp only [length, ↓reduceIte, median, picked, Std.bind_ok, Std.uncurry_apply_pair, SumDispatch.with_slots,
    Std.bind_assoc]

theorem middle_selectionEven_holds : middle_selectionEven := by
  intro state xs span op high low nonempty picked
  rw [middle_selection state xs span op]
  have length : xs.val.length ≠ 0 := by simpa using nonempty
  simp only [length, ↓reduceIte, median, picked, Std.bind_ok, Std.uncurry_apply_pair, SumDispatch.with_slots]

def Checks.meanDispatch : Prop := Dispatch .Mean mean

theorem meanDispatch : Checks.meanDispatch := SumDispatch.dispatch_of_selection .Mean mean average

def Checks.medianDispatch : Prop := Dispatch .Median median

theorem medianDispatch : Checks.medianDispatch :=
  SumDispatch.dispatch_of_selection .Median median middle_selection

def Checks.quotient : Prop :=
  ∀ (n : MeanQuotientRunSpec.Divisor) (scale : DecimalScale) (v : feelite_decnum.wide.Wide),
    (do
      let i ← feelite.feelite_decnum.DecimalScale.get scale
      let target ← -. i
      StackExtract.feelite_decnum.fixed_division.mean_quotient.calculate v target n) =
    (do
      let i ← feelite.feelite_decnum.DecimalScale.get scale
      let target ← -. i
      SumLink.calculate v target n)

theorem quotient : Checks.quotient := by
  intro n scale v
  rfl

def Checks.divisors : Prop :=
  Increment → (∃ n, count 1#u64 = .ok n ∧ AggregateTerms.Denominator n 2) ∧
  ∀ xs : Slice Value, 0 < xs.val.length →
    ∃ n, divisor xs = .ok n ∧ AggregateTerms.Denominator n xs.val.length

theorem divisors : Checks.divisors := by
  rintro ⟨one, minimum, add⟩
  constructor
  · simpa only [count, minimum, Std.bind_ok, show (1#u64).val + 1 = 2 by rfl] using add 1#u64 (by rw [U64.max_eq]; decide)
  intro xs pos
  obtain ⟨k, sub, diff, _⟩ :=
    DivisionProof.checked (Usize.sub_spec (x := Slice.len xs) (y := 1#usize) (by simpa using (show 1 ≤ xs.val.length from pos)))
  rw [Slice.len_val] at diff
  change k.val = xs.val.length - 1 at diff
  have bound : Usize.max ≤ U64.max := by
    rcases Usize.bounds_eq with h | h
    · rw [h, U32.max_eq, U64.max_eq]; decide
    · rw [h]
  have size := xs.property.trans bound
  have wide : k.val < U64.max := by omega
  have cast : (UScalar.cast .U64 k).val = k.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    exact lt_of_lt_of_le wide (by rw [U64.max_eq]; decide)
  obtain ⟨n, call, den⟩ := add (UScalar.cast .U64 k) (by rwa [cast])
  rw [cast, show k.val + 1 = xs.val.length by omega] at den
  exact ⟨n, by rw [divisor, sub, Std.bind_ok, count, minimum, Std.bind_ok, call], den⟩

end
end Feelite.MeanDispatch

#print axioms Feelite.SumArguments.numericBinding
#print axioms Feelite.MeanDispatch.average
#print axioms Feelite.MeanDispatch.middle_selection
#print axioms Feelite.MeanDispatch.quotient
#print axioms Feelite.MeanDispatch.meanDispatch
#print axioms Feelite.MeanDispatch.medianDispatch
#print axioms Feelite.MeanDispatch.divisors
