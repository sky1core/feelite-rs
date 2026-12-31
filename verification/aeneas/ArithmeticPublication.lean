import ArithmeticCalculation
import ArithmeticRun
import OutcomeProjection

namespace Feelite.NestedArithmetic

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage
open OutcomeCall.syntax.ast (Expr)
open OperandCall.value (Value)
open LinearArithmeticExtract.eval.linear (LinearProgram)
open LinearArithmeticExtract.eval.source_eval (evaluate)
open OutcomeCall.eval (evaluate_host_aware_from_state)
open ExactOperators.Checks (operatorName)
open PowerDiagnostics (overflow)
open feelite.diagnostic (Diagnostic)

noncomputable section

abbrev Returned := Result (core.result.Result OutcomeCall.outcome.EvaluationOutcome feelite.outcome.RuntimeFailure)

def Stored (e : Expr) (t : PowerBudgetExtract.eval.state.Evaluation) (out : OutcomeAt) : Expected → Prop
  | .error (span, o) => out = .ok (.Err (overflow span (operatorName o)), t)
  | .ok q => ∃ n, Representation e q n ∧ out = .ok (.Ok (.Number n), t)

open OutcomeCall.eval.evaluate_host_aware.closure.Insts
  (CoreOpsFunctionFnOnceTupleValueResultValueEvaluationFailure)

abbrev publish (program : LinearProgram) (initial : Outcome Value) :=
  OutcomeCall.core.result.Result.and_then
    CoreOpsFunctionFnOnceTupleValueResultValueEvaluationFailure initial program

inductive Channel : Outcome Value → Returned → Prop where
  | accept (v : Value) : Channel (.Ok v) (.ok (.Ok (.Value v)))
  | reject (d : Diagnostic) : Channel (.Err (.SemanticStop d)) (.ok (.Ok (.NullWithError d)))
  | stop : Channel (.Err (.Runtime .Cancelled)) (.ok (.Err .Cancelled))
  | failure (d : Diagnostic) : Channel (.Err (.Failure d)) (.ok (.Err (.Diagnostic d)))

theorem deliver {s t : PowerBudgetExtract.eval.state.Evaluation}
    {program : LinearProgram} {steps : Usize} (clean : t.warnings.val = [])
    {initial final : Outcome Value} {out : Returned}
    (run : evaluate.answer s program steps = .ok (initial, t))
    (check : publish program initial = .ok final)
    (channel : Channel final out) :
    evaluate_host_aware_from_state s program steps = out := by
  unfold publish at check
  simp only [evaluate_host_aware_from_state, run, Std.bind_ok, Std.uncurry_apply_pair, check]
  cases channel with
  | accept _ => simp [alloc.vec.Vec.is_empty, clean]
  | reject d =>
    simp only [(OutcomeDelivery.semantic t.warnings d).1, OutcomeDelivery.withError, clean,
      List.length_nil, ite_true, Std.bind_ok]
  | stop => rfl
  | failure d =>
    simp only [core.convert.IntoFrom.into,
      OutcomeCall.outcome.RuntimeFailure.Insts.CoreConvertFromDiagnostic.from]
    change Std.bind (.ok (.Diagnostic d : feelite.outcome.RuntimeFailure))
      (fun error => (.ok (.Err error) : Returned)) = _
    rw [Std.bind_ok]

theorem checked {n : Number} {program : LinearProgram} {op : Str} {answer : Outcome Unit}
    (operation : program.origin.operation.text program = .ok op)
    (status : PublicationExtract.eval.publication.validate (.Number n) program.origin.span op = .ok answer) :
    publish program (.Ok (.Number n)) =
      .ok (match answer with | .Ok _ => .Ok (.Number n) | .Err f => .Err f) := by
  cases answer <;> simp only [publish, OutcomeCall.core.result.Result.and_then,
    CoreOpsFunctionFnOnceTupleValueResultValueEvaluationFailure.call_once,
    operation, OutcomeCall.eval.publication.validate, status, core.result.Result.map, Std.bind_ok,
    OutcomeCall.eval.evaluate_host_aware.closure.closure.Insts.CoreOpsFunctionFnOnceTupleTupleValue.call_once,
    bind_tc_ok]

end
end Feelite.NestedArithmetic

#print axioms Feelite.NestedArithmetic.deliver
#print axioms Feelite.NestedArithmetic.checked
