import ObservedConversionCallRun
import PowerDiagnostics

open Aeneas Aeneas.Std

namespace Feelite.CallExecution

open CallInstructions CallLowering
open OutcomeCall.«syntax».ast (Expr)
open PowerBudgetExtract (Polls)
open PowerBudgetExtract.eval.state (Evaluation)
open LinearStringExtract.eval.source_eval (evaluate step step_refusal)
open LinearStringExtract.eval.state (StepBudget StepRefusal)

open private make from PowerDiagnostics

noncomputable section

def conversionLimit (span : feelite.diagnostic.Span) (op : Str) : feelite.diagnostic.Diagnostic :=
  ⟨span, .Borrowed (toStr "RESOURCE_LIMIT"), op,
    toStr "evaluated expression limit exceeded", none, toStr ""⟩

theorem conversion_step_limit (text : PowerDiagnostics.Text) (root child : Expr)
    (a : feelite.number.Number) (span : feelite.diagnostic.Span) (op : Str) :
    step_refusal .Limit ⟨span, .Static op⟩ (conversionOne root child (.Number a)) =
      .ok (.Failure (conversionLimit span op)) := by
  have printed : Std.bind (feelite.diagnostic.Diagnostic.new
      (core.convert.IntoFrom feelite.alloc.string.String.Insts.CoreConvertFromShared0Str)
      span (toStr "RESOURCE_LIMIT") (toStr "evaluated expression limit exceeded"))
      (fun d => d.at_operation op) = .ok (conversionLimit span op) := by
    simp only [make text, feelite.diagnostic.Diagnostic.at_operation, core.convert.IntoFrom.into,
      text.2.1, Std.bind_ok, conversionLimit]
  simp only [step_refusal, LinearStringExtract.eval.linear.Operation.text, Std.bind_ok]
  rw [← Std.bind_assoc]
  change Std.bind
    (Std.bind _ (fun d => feelite.diagnostic.Diagnostic.at_operation d op))
    _ = _
  rw [printed, Std.bind_ok]
  rfl

theorem stop_conversion_copy (poll : Polls) (root child : Expr) (a : feelite.number.Number)
    (s : Evaluation) (steps : Usize) (budget : StepBudget)
    (reason : StepRefusal) (failure : feelite.eval.failure.EvaluationFailure)
    (reported : step_refusal reason (site child) (conversionOne root child (.Number a)) = .ok failure)
    (stop : StepBudget.spend_step.observed poll 0#u32 ⟨steps⟩ s.context =
      .ok (.Err reason, budget)) :
    evaluate.answer.observed poll s (conversionOne root child (.Number a)) steps =
      .ok (.Err failure, s) := by
  let program := conversionOne root child (.Number a)
  have copyAt : At program 0#u32 (.Copy 1#u32 (.Constant 0#u32)) (site child) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  apply run (initial_two (program := program) rfl) (initial_budget steps)
  apply Run.refused
  rw [step_copy s ⟨steps⟩ 1#u32 (.Constant 0#u32) copyAt, guarded_refused stop reported]

theorem stop_conversion_call (poll : Polls) (lib : Library) (root child : Expr)
    (a : feelite.number.Number) (s : Evaluation) (steps : Usize) (b₁ b₂ : StepBudget)
    (reason : StepRefusal) (failure : feelite.eval.failure.EvaluationFailure)
    (reported : step_refusal reason ⟨root.span, .Static (toStr "string")⟩
      (conversionOne root child (.Number a)) = .ok failure)
    (admitted : StepBudget.spend_step.observed poll 0#u32 ⟨steps⟩ s.context =
      .ok (.Ok (), b₁))
    (stop : StepBudget.spend_step.observed poll 1#u32 b₁ s.context =
      .ok (.Err reason, b₂)) :
    evaluate.answer.observed poll s (conversionOne root child (.Number a)) steps =
      .ok (.Err failure, s) := by
  let program := conversionOne root child (.Number a)
  have copyAt : At program 0#u32 (.Copy 1#u32 (.Constant 0#u32)) (site child) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have callAt : At program 1#u32 (.Call 0#u32 1#u32 0#u32) ⟨root.span, .Static (toStr "string")⟩ :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have constant : Index program.constants 0#u32 = .ok (.Number a) := index_vector _ _ rfl rfl
  have clone : LinearStringExtract.value.Value.Insts.CoreCloneClone.clone (.Number a) =
      .ok (.Number a) := by
    simp only [LinearStringExtract.value.Value.Insts.CoreCloneClone.clone, copy lib, Std.bind_ok]
  apply run (initial_two (program := program) rfl) (initial_budget steps)
  have copied := copy_admitted (next := 1#u32) copyAt constant clone
    (items := [.Null, .Null]) (bound := by simp; scalar_tac) (offset := 1) rfl
    (by scalar_tac) admitted (by rfl)
  apply Run.next (by simpa only [List.set] using copied)
  apply Run.refused
  exact call_refused s b₁ b₂ callAt stop reported

end
end Feelite.CallExecution
