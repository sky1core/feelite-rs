import ObservedConversionCallRun

open Aeneas Aeneas.Std

namespace Feelite.CallExecution

open CallInstructions CallLowering
open OutcomeCall.«syntax».ast (Expr)
open PowerBudgetExtract (Polls)
open PowerBudgetExtract.eval.state (Evaluation)
open LinearStringExtract.eval.source_eval (evaluate step)
open LinearStringExtract.eval.state (StepBudget)

noncomputable section

theorem stop_conversion_copy (poll : Polls) (root child : Expr) (a : feelite.number.Number)
    (s : Evaluation) (budget : StepBudget)
    (stop : StepBudget.spend_step.observed poll 0#u32 ⟨1000000#usize⟩ s.context =
      .ok (.Err .Cancelled, budget)) :
    evaluate.answer.observed poll s (conversionOne root child (.Number a)) =
      .ok (.Err (.Runtime .Cancelled), s) := by
  let program := conversionOne root child (.Number a)
  have copyAt : At program 0#u32 (.Copy 1#u32 (.Constant 0#u32)) (site child) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  apply run (initial_two (program := program) rfl) initial_budget
  apply Run.refused
  rw [step_copy s ⟨1000000#usize⟩ 1#u32 (.Constant 0#u32) copyAt, guarded_cancelled stop]

theorem stop_conversion_call (poll : Polls) (lib : Library) (root child : Expr)
    (a : feelite.number.Number) (s : Evaluation) (b₁ b₂ : StepBudget)
    (admitted : StepBudget.spend_step.observed poll 0#u32 ⟨1000000#usize⟩ s.context =
      .ok (.Ok (), b₁))
    (stop : StepBudget.spend_step.observed poll 1#u32 b₁ s.context =
      .ok (.Err .Cancelled, b₂)) :
    evaluate.answer.observed poll s (conversionOne root child (.Number a)) =
      .ok (.Err (.Runtime .Cancelled), s) := by
  let program := conversionOne root child (.Number a)
  have copyAt : At program 0#u32 (.Copy 1#u32 (.Constant 0#u32)) (site child) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have callAt : At program 1#u32 (.Call 0#u32 1#u32 0#u32) ⟨root.span, .Static (toStr "string")⟩ :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have constant : Index program.constants 0#u32 = .ok (.Number a) := index_vector _ _ rfl rfl
  have clone : LinearStringExtract.value.Value.Insts.CoreCloneClone.clone (.Number a) =
      .ok (.Number a) := by
    simp only [LinearStringExtract.value.Value.Insts.CoreCloneClone.clone, copy lib, Std.bind_ok]
  apply run (initial_two (program := program) rfl) initial_budget
  have copied := copy_admitted (next := 1#u32) copyAt constant clone
    (items := [.Null, .Null]) (bound := by simp; scalar_tac) (offset := 1) rfl
    (by scalar_tac) admitted (by rfl)
  apply Run.next (by simpa only [List.set] using copied)
  apply Run.refused
  exact call_cancelled s b₁ b₂ callAt stop

end
end Feelite.CallExecution
