import RootDispatch
import BoundaryStore

namespace Feelite.ExpLogDispatch

open Aeneas Aeneas.Std BoundarySpec
open ScalarArguments (single first)
open OperandCall.value (Value)
open ScalarExtract.eval.builtin_binding (check_numeric_arguments)
open private issue storageValue from RootDispatch
noncomputable section
open StackExtract.eval.builtin_transcendental (evaluate exp)
open feelite.feelite_decnum (DecimalScale)
open feelite_decnum.fixed_exp_log (decimal_log)
open PowerDiagnostics (Text)
open TranscendentalCaller (ThenSome)
open RestatementView (stored IsNarrow WideReads ValidSlots)

noncomputable def logError (span : Span) (op : Str) :=
  RootDispatch.invalid span op (toStr "log is defined only for values greater than zero")

def Checks.log_invalid : Prop :=
  NumericBinding.Library → Text → ThenSome →
  ∀ slots (s : DecimalScale) op span n v, ValidSlots slots → RestatementView.stored n = v → value v ≤ 0 → (IsNarrow n ∨ WideReads) →
    evaluate slots s .Log op span (single (.Number n)) = .ok (.Err (logError span op), slots)

theorem log_invalid_run :
  NumericBinding.Library → Text → ThenSome →
  ∀ slots (s : DecimalScale) op span n v, RestatementView.stored n = v → value v ≤ 0 → (IsNarrow n ∨ WideReads) →
    evaluate slots s .Log op span (single (.Number n)) = .ok (.Err (logError span op), slots) := by
  intro lib text choose slots s op span n v fields le read
  have accepted : check_numeric_arguments span op .One (single (.Number n)) = .ok (.Ok ()) :=
    NumericBinding.single lib span op (some n)
  have guard := TranscendentalCaller.log_guard choose v.1
  have sign : ¬ 0 < RestatementView.value v.1 := by
    rw [← storageValue]
    exact not_lt.mpr le
  simp only [evaluate, accepted, first, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    RootDispatch.readOperand n read, fields, guard, RootDispatch.operandValue,
    ite_eq_right sign, StackExtract.core.option.Option.ok_or_else,
    evaluate.closure_2.Insts.CoreOpsFunctionFnOnceTupleEvaluationFailure.call_once, issue text,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok, logError]

theorem log_invalid : Checks.log_invalid := by
  intro lib text choose slots s op span n v _
  exact log_invalid_run lib text choose slots s op span n v

def Checks.logarithm : Prop :=
  NumericBinding.Library → ThenSome →
  ∀ slots (s : DecimalScale) op span n x, RestatementView.stored n = x → (IsNarrow n ∨ WideReads) → 0 < value x →
    let run := evaluate slots s .Log op span (single (.Number n))
    run = (do
      let v ← decimal_log x.1 s
      DecimalRootCaller.publishAs Value.Number slots span op v)

theorem logarithm : Checks.logarithm := by
  intro lib choose slots s op span n x fields read pos
  have accepted : check_numeric_arguments span op .One (single (.Number n)) = .ok (.Ok ()) :=
    NumericBinding.single lib span op (some n)
  have guard := TranscendentalCaller.log_guard choose x.1
  have sign : 0 < RestatementView.value x.1 := by
    rw [← storageValue]
    exact pos
  simp only [evaluate, accepted, first, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    RootDispatch.readOperand n read, fields, guard, RootDispatch.operandValue,
    ite_eq_left sign, StackExtract.core.option.Option.ok_or_else]
  apply congrArg (Std.bind (decimal_log x.1 s))
  funext v
  exact RootDispatch.publish_eq slots span op v

abbrev onError :=
  StackExtract.eval.builtin_transcendental.exp.closure.Insts.CoreOpsFunctionFnOnceTupleFixedExpLogErrorEvaluationFailure.call_once

def Checks.exponential : Prop :=
  NumericBinding.Library →
  ∀ slots (s : DecimalScale) op span n x, RestatementView.stored n = x → (IsNarrow n ∨ WideReads) →
    let run := evaluate slots s .Exp op span (single (.Number n))
    run = (do
      let outcome ← exp span op x.1 s
      match outcome with
      | .Ok v => DecimalRootCaller.publishAs Value.Number slots span op v
      | .Err failure => .ok (.Err failure, slots))

theorem exponential : Checks.exponential := by
  intro lib slots s op span n x fields read
  have accepted : check_numeric_arguments span op .One (single (.Number n)) = .ok (.Ok ()) :=
    NumericBinding.single lib span op (some n)
  simp only [evaluate, accepted, first, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    RootDispatch.readOperand n read, fields]
  apply congrArg (Std.bind (exp span op x.1 s))
  funext outcome
  cases outcome with
  | Ok v => simpa only [Std.bind_ok] using RootDispatch.publish_eq slots span op v
  | Err failure =>
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, Std.bind_ok]

end
end Feelite.ExpLogDispatch
#print axioms Feelite.ExpLogDispatch.log_invalid
#print axioms Feelite.ExpLogDispatch.logarithm
#print axioms Feelite.ExpLogDispatch.exponential
