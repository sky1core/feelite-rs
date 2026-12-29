import ConversionCallInstruction
import StringCallExecution
import ConversionCallLowering

open Aeneas Aeneas.Std

namespace Feelite.CallExecution

open CallInstructions
open CallLowering
open OperandCall.value (Value)
open OutcomeCall.«syntax».ast (Expr)
open PowerBudgetExtract.eval.state (Evaluation)
open LinearStringExtract.eval (finish_conversion)
open LinearStringExtract.eval.state (StepBudget)
open LinearStringExtract.eval.linear (LinearProgram Site)
open LinearStringExtract.eval.source_eval (step evaluate)

noncomputable section

theorem run_conversion_one (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone) (rangeClone : CallInstructions.RangeCloned) (lib : Library)
    (root child : Expr) (a : feelite.number.Number)
    (kind : root.kind = .Conversion .String (unaryArgs child)) (arg : child.kind = .Number a)
    (s t : Evaluation) (b₁ b₂ : StepBudget)
    (outcome : core.result.Result Value feelite.eval.failure.EvaluationFailure)
    (guard₁ : StepBudget.spend_step ⟨1000000#usize⟩ s.context = .ok (.Ok (), b₁))
    (guard₂ : StepBudget.spend_step b₁ s.context = .ok (.Ok (), b₂))
    (body : finish_conversion s .String (oneArgument (.Number a)) root.span = .ok (outcome, t)) :
    (do let program ← LinearProgram.lower root; evaluate.answer s program) = .ok (outcome, t) := by
  rw [lower_conversion_one borrowed cloned lib root child a kind arg]
  simp only [bind_tc_ok]
  let program := conversionOne root child (.Number a)
  let atCall : Site := ⟨root.span, .Static (toStr "string")⟩
  have load : At program 0#u32 (.Copy 1#u32 (.Constant 0#u32)) (site child) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have halt : At program 2#u32 (.Finish 0#u32) atCall :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have argAt : Index program.constants 0#u32 = .ok (.Number a) := index_vector _ _ rfl rfl
  have copyArg : LinearStringExtract.value.Value.Insts.CoreCloneClone.clone (.Number a) = .ok (.Number a) := by
    simp only [LinearStringExtract.value.Value.Insts.CoreCloneClone.clone, copy lib, Std.bind_ok]
  apply run_one (callSite := atCall) rfl load halt argAt copyArg guard₁ guard₂
  have callAt : At program 1#u32 (.Call 0#u32 1#u32 0#u32) atCall :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have entry : Index program.calls 0#u32 = .ok ⟨.Conversion .String, 1#u32, none⟩ :=
    index_vector _ _ rfl rfl
  have stepCall := step_conversion rangeClone s b₁ 0#u32 1#u32 0#u32 1#u32 .String
    oneWindow (oneArgument (.Number a)) callAt entry (show atCall.operation.text program = .ok (toStr "string") by rfl)
    (single_window 1#u32 .Null (.Number a))
  simpa only [atCall, body] using stepCall

end
end Feelite.CallExecution
