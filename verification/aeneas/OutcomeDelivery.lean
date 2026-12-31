import OutcomeExecution
import OutcomeProjection

namespace Feelite.OutcomeDelivery

open Aeneas Aeneas.Std
open OutcomeCall.outcome (EvaluationOutcome)
open OutcomeCall.eval.linear (LinearProgram Operation)
open OutcomeCall.eval.state (Evaluation)
open OperandCall.value (Value)
open feelite.diagnostic (Diagnostic)
open feelite.eval.failure (EvaluationFailure)
open OutcomeCall.eval (evaluate_host_aware_from_state)
open OutcomeCall.eval.source_eval (evaluate)
open OutcomeCall.eval.publication (validate)

abbrev Returned :=
  Result (core.result.Result EvaluationOutcome feelite.outcome.RuntimeFailure)

def reports (w : alloc.vec.Vec Diagnostic) (r : Returned) : EvaluationFailure → Prop
  | .SemanticStop d => r = .ok (.Ok (withError w d)) ∧
      EvaluationOutcome.into_value_result (withError w d) = .ok (.Err d)
  | .SubsetStop d => r = .ok (.Ok (.Invalid w d)) ∧
      EvaluationOutcome.into_value_result (.Invalid w d) = .ok (.Err d)
  | .Runtime err => r = .ok (.Err err)
  | .Failure d => r = (do
      let err ← OutcomeCall.outcome.RuntimeFailure.Insts.CoreConvertFromDiagnostic.from d
      .ok (.Err err))

def success (w : alloc.vec.Vec Diagnostic) (v : Value) : EvaluationOutcome :=
  if w.val.length = 0 then .Value v else .WithWarnings v w none

def Checks.failed : Prop :=
  ∀ {state next : Evaluation} {program : LinearProgram} {steps : Usize} {f : EvaluationFailure},
    evaluate.answer state program steps = .ok (.Err f, next) →
    reports next.warnings (evaluate_host_aware_from_state state program steps) f

def Checks.diagnostic : Prop :=
  ∀ {state next : Evaluation} {program : LinearProgram} {steps : Usize} {d : Diagnostic},
    evaluate.answer state program steps = .ok (.Err (.Failure d), next) →
    evaluate_host_aware_from_state state program steps = .ok (.Err (.Diagnostic d))

def Checks.stopped : Prop :=
  ∀ {state next : Evaluation} {program : LinearProgram} {steps : Usize},
    evaluate.answer state program steps = .ok (.Err (.Runtime .Cancelled), next) →
    evaluate_host_aware_from_state state program steps = .ok (.Err .Cancelled)

def Checks.refused : Prop :=
  ∀ {state next : Evaluation} {program : LinearProgram} {steps : Usize} {origin : Str}
    {v : Value} {f : EvaluationFailure},
    program.origin.operation.text program = .ok origin →
    evaluate.answer state program steps = .ok (.Ok v, next) →
    validate v program.origin.span origin = .ok (.Err f) →
    reports next.warnings (evaluate_host_aware_from_state state program steps) f

def Checks.accepted : Prop :=
  ∀ {state next : Evaluation} {program : LinearProgram} {steps : Usize} {origin : Str} {v : Value},
    program.origin.operation.text program = .ok origin →
    evaluate.answer state program steps = .ok (.Ok v, next) →
    validate v program.origin.span origin = .ok (.Ok ()) →
    evaluate_host_aware_from_state state program steps = .ok (.Ok (success next.warnings v)) ∧
    EvaluationOutcome.into_value_result (success next.warnings v) = .ok (.Ok v)

open OutcomeCall.eval.evaluate_host_aware.closure.Insts
  (CoreOpsFunctionFnOnceTupleValueResultValueEvaluationFailure)
open OutcomeCall.eval.evaluate_host_aware.closure.closure.Insts
  (CoreOpsFunctionFnOnceTupleTupleValue)

variable {state next : Evaluation} {program : LinearProgram} {steps : Usize}

private theorem report_failure {f : EvaluationFailure}
    {initial : core.result.Result Value EvaluationFailure}
    (run : evaluate.answer state program steps = .ok (initial, next))
    (done : OutcomeCall.core.result.Result.and_then
      CoreOpsFunctionFnOnceTupleValueResultValueEvaluationFailure
      initial program = .ok (.Err f)) :
    reports next.warnings (evaluate_host_aware_from_state state program steps) f := by
  simp only [evaluate_host_aware_from_state, run, Std.bind_ok, Std.uncurry_apply_pair, done]
  cases f with
  | Runtime => rfl
  | SubsetStop d => exact ⟨rfl, rfl⟩
  | SemanticStop d =>
    refine ⟨?_, (semantic _ _).2⟩
    simp only [(semantic _ _).1, Std.bind_ok]
  | Failure d => rfl

theorem failed : Checks.failed := by
  intro state next program steps f run
  exact report_failure run rfl

theorem diagnostic : Checks.diagnostic := by
  intro state next program steps d run
  simpa only [reports, OutcomeCall.outcome.RuntimeFailure.Insts.CoreConvertFromDiagnostic.from,
    Std.bind_ok] using failed run

theorem stopped : Checks.stopped := by
  intro state next program steps run
  exact failed run

theorem refused : Checks.refused := by
  intro state next program steps origin v f spelling run rejected
  apply report_failure run
  simp only [OutcomeCall.core.result.Result.and_then,
    CoreOpsFunctionFnOnceTupleValueResultValueEvaluationFailure.call_once,
    spelling, rejected, core.result.Result.map, Std.bind_ok]

theorem accepted : Checks.accepted := by
  intro state next program steps origin v spelling run valid
  simp only [evaluate_host_aware_from_state, run, Std.bind_ok, Std.uncurry_apply_pair,
    OutcomeCall.core.result.Result.and_then,
    CoreOpsFunctionFnOnceTupleValueResultValueEvaluationFailure.call_once,
    spelling, valid, core.result.Result.map, alloc.vec.Vec.is_empty,
    CoreOpsFunctionFnOnceTupleTupleValue.call_once, success]
  split <;> simp_all <;> rfl

end Feelite.OutcomeDelivery
#print axioms Feelite.OutcomeDelivery.failed
#print axioms Feelite.OutcomeDelivery.diagnostic
#print axioms Feelite.OutcomeDelivery.stopped
#print axioms Feelite.OutcomeDelivery.refused
#print axioms Feelite.OutcomeDelivery.accepted
