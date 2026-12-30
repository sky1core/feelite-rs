import BuiltinCallRun

namespace Feelite.AggregateRun

open Aeneas Aeneas.Std
open OperandCall.value (Value)
open PowerBudgetExtract (Polls)
open PowerBudgetExtract.eval.state (Evaluation)
open LinearAggregateExtract.eval.linear (LinearProgram Site Instr)
open LinearAggregateExtract.eval.source_eval (evaluate step)
open LinearAggregateExtract.eval.state (StepBudget)
open CallExecution CallInstructions CallLowering

noncomputable section

private theorem budget_debit (before after : Usize)
    (remaining : before.val = after.val + 1) :
    Usize.checked_sub before 1#usize = some after := by
  have spec := Usize.checked_sub_bv_spec before 1#usize
  cases debit : Usize.checked_sub before 1#usize with
  | none =>
    rw [debit] at spec
    scalar_tac
  | some rest =>
    rw [debit] at spec
    congr
    apply UScalar.eq_of_val_eq
    scalar_tac

theorem admitted (polls : Polls) (pc : U32) (s : Evaluation) (before after : Usize)
    (remaining : before.val = after.val + 1) (reply : polls pc s.context = .ok false) :
    StepBudget.spend_step.observed (polls pc) ⟨before⟩ s.context = .ok (.Ok (), ⟨after⟩) := by
  simp only [StepBudget.spend_step.observed, reply, Std.bind_ok, Bool.false_eq_true,
    ↓reduceIte, lift, budget_debit before after remaining]

theorem stopped (polls : Polls) (pc : U32) (s : Evaluation) (budget : StepBudget)
    (reply : polls pc s.context = .ok true) :
    StepBudget.spend_step.observed (polls pc) budget s.context = .ok (.Err .Cancelled, budget) := by
  simp only [StepBudget.spend_step.observed, reply, Std.bind_ok, ↓reduceIte]

def Cancelled (s : Evaluation) : Answer := .ok (.Err (.Runtime .Cancelled), s)

theorem stopped_at_copy {polls : Polls} {program : LinearProgram} {s : Evaluation}
    {machine : LinearAggregateExtract.eval.source_eval.Machine}
    {site : Site} {budget : StepBudget} {dest : U32}
    {operand : LinearAggregateExtract.eval.linear.Operand}
    (atPc : At program machine.pc (.Copy dest operand) site)
    (reply : polls machine.pc s.context = .ok true) :
    Run polls program s machine budget (Cancelled s) := by
  apply Run.refused
  rw [step_copy s budget dest operand atPc, guarded_cancelled (stopped _ _ _ _ reply)]

theorem stopped_at_call {polls : Polls} {program : LinearProgram} {s : Evaluation}
    {machine : LinearAggregateExtract.eval.source_eval.Machine}
    {site : Site} {budget : StepBudget} {dest first id : U32}
    (atPc : At program machine.pc (.Call dest first id) site)
    (reply : polls machine.pc s.context = .ok true) :
    Run polls program s machine budget (Cancelled s) := by
  apply Run.refused
  exact call_cancelled s budget budget atPc (stopped _ _ _ _ reply)

private theorem copied (lib : Library) (n : feelite.number.Number) :
    LinearAggregateExtract.value.Value.Insts.CoreCloneClone.clone (.Number n) = .ok (.Number n) := by
  simp only [LinearAggregateExtract.value.Value.Insts.CoreCloneClone.clone, copy lib, Std.bind_ok]

theorem cancel_one (lib : Library) (polls : Polls) (s : Evaluation)
    (root child : OutcomeCall.«syntax».ast.Expr) (fn : OutcomeCall.«syntax».names.Builtin)
    (n : feelite.number.Number)
    (stops : polls 0#u32 s.context = .ok true ∨
      polls 0#u32 s.context = .ok false ∧ polls 1#u32 s.context = .ok true) :
    evaluate.answer.observed polls s (builtinOne root child fn (.Number n)) = Cancelled s := by
  let program := builtinOne root child fn (.Number n)
  have load : At program 0#u32 (.Copy 1#u32 (.Constant 0#u32)) (site child) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  apply run (initial_two (program := program) rfl) initial_budget
  rcases stops with early | ⟨first, late⟩
  · exact stopped_at_copy load early
  · have guard := admitted polls 0#u32 s 1000000#usize 999999#usize (by scalar_tac) first
    have found : Index program.constants 0#u32 = .ok (.Number n) := index_vector _ _ rfl rfl
    have copiedArg := copy_admitted (next := 1#u32) load found (copied lib n)
      (items := [.Null, .Null]) (bound := by simp; scalar_tac) (offset := 1) rfl (by scalar_tac) guard rfl
    apply Run.next (by simpa only [List.set] using copiedArg)
    have callAt : At program 1#u32 (.Call 0#u32 1#u32 0#u32) (builtinSite root fn) :=
      ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
    exact stopped_at_call callAt late

theorem cancel_two (lib : Library) (polls : Polls) (s : Evaluation)
    (root left right : OutcomeCall.«syntax».ast.Expr) (fn : OutcomeCall.«syntax».names.Builtin)
    (a b : feelite.number.Number)
    (stops : polls 0#u32 s.context = .ok true ∨
      polls 0#u32 s.context = .ok false ∧ (polls 1#u32 s.context = .ok true ∨
        polls 1#u32 s.context = .ok false ∧ polls 2#u32 s.context = .ok true)) :
    evaluate.answer.observed polls s (builtinTwo root left right fn (.Number a) (.Number b)) =
      Cancelled s := by
  let program := builtinTwo root left right fn (.Number a) (.Number b)
  have load : At program 0#u32 (.Copy 1#u32 (.Constant 0#u32)) (site left) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have loadRight : At program 1#u32 (.Copy 2#u32 (.Constant 1#u32)) (site right) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  apply run (initial_three (program := program) rfl) initial_budget
  rcases stops with early | ⟨first, more⟩
  · exact stopped_at_copy load early
  · have guard := admitted polls 0#u32 s 1000000#usize 999999#usize (by scalar_tac) first
    have found : Index program.constants 0#u32 = .ok (.Number a) := index_vector _ _ rfl rfl
    have copiedLeft := copy_admitted (next := 1#u32) load found (copied lib a)
      (items := [.Null, .Null, .Null]) (bound := by simp; scalar_tac) (offset := 1) rfl (by scalar_tac) guard rfl
    apply Run.next (by simpa only [List.set] using copiedLeft)
    rcases more with middle | ⟨second, late⟩
    · exact stopped_at_copy loadRight middle
    · have guard := admitted polls 1#u32 s 999999#usize 999998#usize (by scalar_tac) second
      have found : Index program.constants 1#u32 = .ok (.Number b) := index_vector _ _ rfl rfl
      have copiedRight := copy_admitted (next := 2#u32) loadRight found (copied lib b)
        (items := [.Null, .Number a, .Null]) (bound := by simp; scalar_tac) (offset := 2)
        rfl (by scalar_tac) guard rfl
      apply Run.next (by simpa only [List.set] using copiedRight)
      have callAt : At program 2#u32 (.Call 0#u32 1#u32 0#u32) (builtinSite root fn) :=
        ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
      exact stopped_at_call callAt late

end
end Feelite.AggregateRun
