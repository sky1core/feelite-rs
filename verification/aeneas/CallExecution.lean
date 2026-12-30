import CallRegisters

open Aeneas Aeneas.Std

namespace Feelite.CallExecution

open OperandCall.value (Value)
open PowerBudgetExtract.eval.state (Evaluation)
open LinearScalarExtract.eval.linear (LinearProgram)
open LinearScalarExtract.eval.source_eval (Machine Progress step run_next evaluate)
open LinearScalarExtract.eval.state (StepBudget)
open Feelite.CallInstructions
open CallLowering (vector)

noncomputable section

abbrev Answer := Result (core.result.Result Value feelite.eval.failure.EvaluationFailure × Evaluation)

inductive Run (program : LinearProgram) :
    Evaluation → Machine → StepBudget → Answer → Prop
  | next {s t m n budget budget' result}
      (continued : step s program m budget = .ok (.Ok .Continue, t, n, budget'))
      (tail : Run program t n budget' result) : Run program s m budget result
  | returned {s t m n budget budget' register value discarded}
      (finished : step s program m budget = .ok (.Ok (.Finish register), t, n, budget'))
      (result : n.take_temp register = .ok (value, discarded)) :
      Run program s m budget (.ok (.Ok value, t))
  | refused {s t m n budget budget' failure}
      (failureAt : step s program m budget = .ok (.Err failure, t, n, budget')) :
      Run program s m budget (.ok (.Err failure, t))

theorem run_from {program : LinearProgram} {s : Evaluation}
    {m : Machine} {budget : StepBudget} {result : Answer}
    (trace : Run program s m budget result) :
    run_next.answer s program m budget = result := by
  induction trace with
  | next continued _ tail =>
    rw [run_next.answer_next]
    simpa only [continued, Std.bind_ok, Std.uncurry_apply_pair,
      core.result.Result.Insts.CoreOpsTry.branch] using tail
  | returned finished result =>
    rw [run_next.answer_next]
    simp only [finished, result, Std.bind_ok, Std.uncurry_apply_pair,
      core.result.Result.Insts.CoreOpsTry.branch]
  | refused failureAt =>
    rw [run_next.answer_next]
    simp only [failureAt, Std.bind_ok, Std.uncurry_apply_pair,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    simp only [bind_tc_ok, core.convert.FromSame.from, Std.bind_ok]

theorem run {program : LinearProgram} {s : Evaluation}
    {m : Machine} {budget : StepBudget} {result : Answer}
    (initial : Machine.new program (.new _) = .ok m) (steps : StepBudget.new = .ok budget)
    (trace : Run program s m budget result) :
    evaluate.answer s program = result := by
  simp only [evaluate.answer_start, initial, steps, Std.bind_ok]
  exact run_from trace

theorem run_one {program : LinearProgram} {s t : Evaluation}
    {copySite callSite finishSite : LinearScalarExtract.eval.linear.Site}
    {argument : Value} {result : core.result.Result Value feelite.eval.failure.EvaluationFailure}
    {b₁ b₂ : StepBudget}
    (count : program.registers = 2#u32)
    (load : At program 0#u32 (.Copy 1#u32 (.Constant 0#u32)) copySite)
    (halt : At program 2#u32 (.Finish 0#u32) finishSite)
    (constant : Index program.constants 0#u32 = .ok argument)
    (cloned : LinearScalarExtract.value.Value.Insts.CoreCloneClone.clone argument = .ok argument)
    (guard₁ : StepBudget.spend_step ⟨1000000#usize⟩ s.context = .ok (.Ok (), b₁))
    (guard₂ : StepBudget.spend_step b₁ s.context = .ok (.Ok (), b₂))
    (invoke :
      let m := registers 1#u32 (vector [.Null, argument])
      step s program m b₁ =
        guarded s program m callSite b₁ (fun after budget =>
          callOutcome after oneWindow 0#u32 budget (.ok (result, t)))) :
    evaluate.answer s program = .ok (result, t) := by
  apply run (initial_two count) initial_budget
  have copyStep := copy_admitted (next := 1#u32) load constant cloned (items := [.Null, .Null])
    (bound := by simp; scalar_tac) (offset := 1) rfl (by scalar_tac) guard₁ (by rfl)
  apply Run.next (by simpa only [List.set] using copyStep)
  simp only at invoke
  rw [guarded_admitted (pc := 2#u32) guard₂ (by rfl)] at invoke
  change step s program (registers 1#u32 (vector [.Null, argument])) b₁ =
    callOutcome (registers 2#u32 (vector [.Null, argument])) oneWindow 0#u32 b₂ (.ok (result, t)) at invoke
  cases result with
  | Err failure =>
    exact Run.refused (by simpa only [callOutcome, Std.bind_ok, Std.uncurry_apply_pair] using invoke)
  | Ok value =>
    have write := write_at 2#u32 0#u32 0 .Null value (items := [.Null, .Null])
      (bound := by simp; scalar_tac) rfl (zero_register _) (by scalar_tac)
    have callStep : step s program (registers 1#u32 (vector [.Null, argument])) b₁ =
        .ok (.Ok .Continue, t, registers 2#u32 (vector [value, .Null]), b₂) := by
      simpa only [callOutcome, Std.bind_ok, Std.uncurry_apply_pair, clear_one, writeOutcome, write, List.set] using invoke
    apply Run.next callStep
    apply Run.returned (step_finish t b₂ 0#u32 3#u32 halt (by rfl))
    exact take_at 3#u32 0#u32 0 value (items := [value, .Null])
      (bound := by simp; scalar_tac) rfl (zero_register _) (by scalar_tac)

theorem run_two {program : LinearProgram} {s t : Evaluation}
    {leftSite rightSite callSite finishSite : LinearScalarExtract.eval.linear.Site}
    {left right : Value} {result : core.result.Result Value feelite.eval.failure.EvaluationFailure}
    {b₁ b₂ b₃ : StepBudget}
    (count : program.registers = 3#u32)
    (load : At program 0#u32 (.Copy 1#u32 (.Constant 0#u32)) leftSite)
    (loadRight : At program 1#u32 (.Copy 2#u32 (.Constant 1#u32)) rightSite)
    (halt : At program 3#u32 (.Finish 0#u32) finishSite)
    (constant : Index program.constants 0#u32 = .ok left)
    (constantRight : Index program.constants 1#u32 = .ok right)
    (cloned : LinearScalarExtract.value.Value.Insts.CoreCloneClone.clone left = .ok left)
    (clonedRight : LinearScalarExtract.value.Value.Insts.CoreCloneClone.clone right = .ok right)
    (guard₁ : StepBudget.spend_step ⟨1000000#usize⟩ s.context = .ok (.Ok (), b₁))
    (guard₂ : StepBudget.spend_step b₁ s.context = .ok (.Ok (), b₂))
    (guard₃ : StepBudget.spend_step b₂ s.context = .ok (.Ok (), b₃))
    (invoke :
      let m := registers 2#u32 (vector [.Null, left, right])
      step s program m b₂ =
        guarded s program m callSite b₂ (fun after budget =>
          callOutcome after twoWindow 0#u32 budget (.ok (result, t)))) :
    evaluate.answer s program = .ok (result, t) := by
  apply run (initial_three count) initial_budget
  have copyStep := copy_admitted (next := 1#u32) load constant cloned (items := [.Null, .Null, .Null])
    (bound := by simp; scalar_tac) (offset := 1) rfl (by scalar_tac) guard₁ (by rfl)
  apply Run.next (by simpa only [List.set] using copyStep)
  have copyRight := copy_admitted (next := 2#u32) loadRight constantRight clonedRight
    (items := [.Null, left, .Null]) (bound := by simp; scalar_tac)
    (offset := 2) rfl (by scalar_tac) guard₂ (by rfl)
  apply Run.next (by simpa only [List.set] using copyRight)
  simp only at invoke
  rw [guarded_admitted (pc := 3#u32) guard₃ (by rfl)] at invoke
  change step s program (registers 2#u32 (vector [.Null, left, right])) b₂ =
    callOutcome (registers 3#u32 (vector [.Null, left, right])) twoWindow 0#u32 b₃ (.ok (result, t)) at invoke
  cases result with
  | Err failure =>
    exact Run.refused (by simpa only [callOutcome, Std.bind_ok, Std.uncurry_apply_pair] using invoke)
  | Ok value =>
    have write := write_at 3#u32 0#u32 0 .Null value (items := [.Null, .Null, .Null])
      (bound := by simp; scalar_tac) rfl (zero_register _) (by scalar_tac)
    have callStep : step s program (registers 2#u32 (vector [.Null, left, right])) b₂ =
        .ok (.Ok .Continue, t, registers 3#u32 (vector [value, .Null, .Null]), b₃) := by
      simpa only [callOutcome, Std.bind_ok, Std.uncurry_apply_pair, clear_two, writeOutcome, write, List.set] using invoke
    apply Run.next callStep
    apply Run.returned (step_finish t b₃ 0#u32 4#u32 halt (by rfl))
    exact take_at 4#u32 0#u32 0 value (items := [value, .Null, .Null])
      (bound := by simp; scalar_tac) rfl (zero_register _) (by scalar_tac)

end
end Feelite.CallExecution
