import PowerBinary
import PowerAccountSpend
import PowerDiagnostics

namespace Feelite.PowerBinary

open Aeneas Aeneas.Std
open BoundarySpec
open OperandCall.value (Value)
open PowerBudgetExtract
open PowerBudgetExtract.eval.state (Evaluation)
open PowerAccountSpend (Checked OptionResult positive_forwards zero)
open PowerDiagnostics (Text)
open OperatorOperands (inject)
open RoundedPowerDriver (spend)
open PowerOperation (Ended ended)
open private make from PowerDiagnostics

noncomputable abbrev convert :=
  BinaryExtract.eval.failure.EvaluationFailure.Insts.CoreConvertFromRuntimeFailure.from

structure Conversions : Prop where
  stop : convert .Cancelled = .ok (.Runtime .Cancelled)
  diagnostic : ∀ d, ∃ f, outcome.RuntimeFailure.Insts.CoreConvertFromDiagnostic.from d = .ok f ∧
    convert f = .ok (.Failure d)

theorem converted (failure : outcome.RuntimeFailure) :
    convert failure = .ok (match failure with
      | feelite.outcome.RuntimeFailure.Diagnostic d => feelite.eval.failure.EvaluationFailure.Failure d
      | other => feelite.eval.failure.EvaluationFailure.Runtime other) := by
  cases failure <;> rfl

theorem stopped : convert .Cancelled = .ok (.Runtime .Cancelled) := by
  rfl

theorem forwarded (d : feelite.diagnostic.Diagnostic) :
    outcome.RuntimeFailure.Insts.CoreConvertFromDiagnostic.from d =
      .ok (feelite.outcome.RuntimeFailure.Diagnostic d) := by
  rfl

theorem conversions : Conversions := by
  constructor
  · exact stopped
  · intro d
    exact ⟨feelite.outcome.RuntimeFailure.Diagnostic d, forwarded d, rfl⟩

def limitError (span : Span) (op : Str) : feelite.diagnostic.Diagnostic :=
  ⟨span, .Borrowed (toStr "RESOURCE_LIMIT"), op,
    toStr "evaluation data throughput limit exceeded", none, toStr ""⟩

def reports (span : Span) (op : Str) (reply : Outcome Value) : Ended → Prop
  | .value v => reply = .Ok (inject v)
  | .failure f => reply = .Err f
  | .stopped => reply = .Err (.Runtime .Cancelled)
  | .limit => reply = .Err (.Failure (limitError span op))

private noncomputable abbrev validate :=
  Evaluation.spend_data.closure.Insts.CoreOpsFunctionFnOnceTupleDiagnostic

theorem limit (text : Text) (span : Span) (op : Str) :
    validate.call_once (span, op) () =
      .ok (limitError span op) := by
  change (do
    let d ← feelite.diagnostic.Diagnostic.new
      (core.convert.IntoFrom feelite.alloc.string.String.Insts.CoreConvertFromShared0Str)
      span (toStr "RESOURCE_LIMIT") (toStr "evaluation data throughput limit exceeded")
    d.at_operation op) = _
  simp only [make text, Std.bind_ok, feelite.diagnostic.Diagnostic.at_operation, core.convert.IntoFrom.into,
    text.2.1, limitError, bind_tc_ok]

theorem charge (text : Text) (opt : OptionResult)
    (s : Evaluation) (span : Span) (op : Str) (units : Usize) (stop : Bool)
    (check : units ≠ 0#usize → Checked s stop) :
    match spend stop s.operations units with
    | .inl left => eval.account_data s span op units =
        .ok (.Ok (), {s with operations := left})
    | .inr e => ∃ f error, eval.account_data s span op units = .ok (.Err f, s) ∧
        convert f = .ok error ∧ reports span op (.Err error) (ended e) := by
  by_cases h : units = 0#usize
  · subst units
    simp [spend, zero]
  have test := check h
  cases stop with
  | true =>
    have checked : evaluation_context.EvaluationContext.is_cancelled s.context = .ok true := test
    simp only [spend, h, ite_false, ite_true]
    refine ⟨.Cancelled, .Runtime .Cancelled, positive_forwards h ?_, conversions.stop, rfl⟩
    simp only [Evaluation.spend_data, checked, Std.bind_ok, ite_true]
  | false =>
    have checked : evaluation_context.EvaluationContext.is_cancelled s.context = .ok false :=
      test
    cases sub : Usize.checked_sub s.operations units with
    | some left =>
      simp only [spend, h, ite_false, Bool.false_eq_true, sub]
      apply positive_forwards h
      have ok := opt.1 left (span, op)
      simp only [Evaluation.spend_data, checked, Std.bind_ok,
        Bool.false_eq_true, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch, lift, sub, ok]
    | none =>
      obtain ⟨f, tagged, cast⟩ := conversions.diagnostic (limitError span op)
      simp only [spend, h, ite_false, Bool.false_eq_true, sub]
      refine ⟨f, .Failure (limitError span op), positive_forwards h ?_, cast, rfl⟩
      simp only [Evaluation.spend_data, checked, Std.bind_ok,
        Bool.false_eq_true, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch, lift, sub,
        opt.2 _ _ (limit text span op), core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        tagged, bind_tc_ok]

end Feelite.PowerBinary

#print axioms Feelite.PowerBinary.converted
#print axioms Feelite.PowerBinary.stopped
#print axioms Feelite.PowerBinary.forwarded
#print axioms Feelite.PowerBinary.conversions
#print axioms Feelite.PowerBinary.limit
#print axioms Feelite.PowerBinary.charge
