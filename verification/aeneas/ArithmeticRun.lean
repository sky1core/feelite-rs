import ArithmeticInstructions
import Batteries.Tactic.OpenPrivate

namespace Feelite.NestedArithmetic

open Aeneas Aeneas.Std
open BoundarySpec (Outcome Failure Span)
open OperandCall.value (Value)
open PowerBudgetExtract (Poll)
open PowerBudgetExtract.eval.state (Evaluation)
open PowerBudgetExtract.evaluation_context (EvaluationContext)
open LinearArithmeticExtract.eval.linear (LinearProgram Site Instr Operand)
open LinearArithmeticExtract.eval.state (StepBudget)
open LinearArithmeticExtract.eval.source_eval (Machine Progress step step_refusal run_next evaluate)
open private make from PowerDiagnostics

noncomputable section

def limit (span : Span) (op : Str) : feelite.diagnostic.Diagnostic :=
  ⟨span, .Borrowed (toStr "RESOURCE_LIMIT"), op,
    toStr "evaluated expression limit exceeded", none, toStr ""⟩

theorem refusal_diagnostic (text : PowerDiagnostics.Text) (site : Site) (program : LinearProgram) (op : Str)
    (operation : site.operation.text program = .ok op) :
    step_refusal .Limit site program = .ok (.Failure (limit site.span op)) := by
  have printed : Std.bind (feelite.diagnostic.Diagnostic.new
      (core.convert.IntoFrom feelite.alloc.string.String.Insts.CoreConvertFromShared0Str)
      site.span (toStr "RESOURCE_LIMIT") (toStr "evaluated expression limit exceeded"))
      (fun d => d.at_operation op) = .ok (limit site.span op) := by
    simp only [make text, feelite.diagnostic.Diagnostic.at_operation, core.convert.IntoFrom.into,
      text.2.1, Std.bind_ok, limit]
  simp only [step_refusal, operation, Std.bind_ok]
  rw [← Std.bind_assoc, printed]
  simp only [Std.bind_ok]
  rfl

theorem guard_admitted (poll : Poll) (state : Evaluation) (program : LinearProgram)
    (machine : Machine) (budget : StepBudget) (site : Site) (body : Machine → StepBudget → Result StepResult)
    (active : poll state.context = .ok false) (enough : 0 < budget.remaining.val) :
    ∃ next : StepBudget, next.remaining.val + 1 = budget.remaining.val ∧
      Instructions.guarded poll state program machine budget site body =
        (do let pc ← machine.pc + 1#u32; body { machine with pc } next) := by
  have checked := Usize.checked_sub_bv_spec budget.remaining 1#usize
  cases h : Usize.checked_sub budget.remaining 1#usize with
  | none =>
    rw [h] at checked
    exfalso
    scalar_tac
  | some left =>
    rw [h] at checked
    refine ⟨⟨left⟩, ?_, ?_⟩
    · have value := checked.2.1
      scalar_tac
    · simp only [Instructions.guarded, StepBudget.spend_step.observed, active, Std.bind_ok,
        Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, lift, h]

theorem guard_cancelled (poll : Poll) (state : Evaluation) (program : LinearProgram)
    (machine : Machine) (budget : StepBudget) (site : Site) (body : Machine → StepBudget → Result StepResult)
    (stopped : poll state.context = .ok true) :
    Instructions.guarded poll state program machine budget site body =
      .ok (.Err (.Runtime .Cancelled), state, machine, budget) := by
  simp only [Instructions.guarded, StepBudget.spend_step.observed, stopped, Std.bind_ok,
    Std.uncurry_apply_pair, ↓reduceIte]
  have refusal : step_refusal .Cancelled site program = .ok (.Runtime .Cancelled) := rfl
  simp only [refusal, Std.bind_ok]

theorem guard_exhausted (text : PowerDiagnostics.Text) (poll : Poll) (state : Evaluation)
    (program : LinearProgram) (machine : Machine) (budget : StepBudget) (site : Site) (op : Str)
    (body : Machine → StepBudget → Result StepResult)
    (active : poll state.context = .ok false) (spent : budget.remaining.val = 0)
    (operation : site.operation.text program = .ok op) :
    Instructions.guarded poll state program machine budget site body =
      .ok (.Err (.Failure (limit site.span op)), state, machine, budget) := by
  have checked := Usize.checked_sub_bv_spec budget.remaining 1#usize
  cases h : Usize.checked_sub budget.remaining 1#usize with
  | some left =>
    rw [h] at checked
    exfalso
    have enough := checked.1
    scalar_tac
  | none =>
    simp only [Instructions.guarded, StepBudget.spend_step.observed, active, Std.bind_ok,
      Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, lift, h,
      refusal_diagnostic text site program op operation]

structure Cursor where
  state : Evaluation
  machine : Machine
  budget : StepBudget

abbrev Schedule := U32 → Poll
abbrev OutcomeAt := Result (Outcome Value × Evaluation)

def scheduleStep (schedule : Schedule) (program : LinearProgram) (atCursor : Cursor) :
    Result StepResult :=
  step.observed (schedule atCursor.machine.pc) atCursor.state program atCursor.machine atCursor.budget

inductive Prefix (schedule : Schedule) (program : LinearProgram) :
    Nat → Cursor → Cursor → Prop where
  | empty (cursor : Cursor) : Prefix schedule program 0 cursor cursor
  | advance {count : Nat} {first next last : Cursor}
      (ran : scheduleStep schedule program first = .ok (.Ok .Continue, next.state, next.machine, next.budget))
      (debited : next.budget.remaining.val + 1 = first.budget.remaining.val)
      (advanced : next.machine.pc.val = first.machine.pc.val + 1)
      (rest : Prefix schedule program count next last) :
      Prefix schedule program (count + 1) first last

theorem Prefix.remaining {schedule program count first last}
    (visited : Prefix schedule program count first last) :
    count + last.budget.remaining.val = first.budget.remaining.val := by
  induction visited with
  | empty => simp
  | advance _ debited _ _ ih => omega

theorem Prefix.position {schedule program count first last}
    (visited : Prefix schedule program count first last) :
    last.machine.pc.val = first.machine.pc.val + count := by
  induction visited with
  | empty => simp
  | advance _ _ advanced _ ih => omega

theorem Prefix.then {schedule program a b first middle last}
    (left : Prefix schedule program a first middle)
    (right : Prefix schedule program b middle last) :
    Prefix schedule program (a + b) first last := by
  induction left with
  | empty => simpa using right
  | advance ran debited advanced _ ih =>
    simpa only [Nat.add_right_comm] using Prefix.advance ran debited advanced (ih right)

theorem Prefix.count_available {schedule program count first last}
    (visited : Prefix schedule program count first last)
    {guards : Nat} (beforeGuard : count < guards)
    (covered : guards ≤ first.budget.remaining.val) :
    0 < last.budget.remaining.val := by
  have remaining := visited.remaining
  omega

def atLoop (schedule : Schedule) (program : LinearProgram) (cursor : Cursor) : OutcomeAt :=
  run_next.answer.scheduled schedule cursor.state program cursor.machine cursor.budget

theorem follow_prefix {schedule program count first last}
    (visited : Prefix schedule program count first last) :
    atLoop schedule program first = atLoop schedule program last := by
  induction visited with
  | empty => rfl
  | advance ran _ _ _ ih =>
    unfold atLoop at ih ⊢
    rw [run_next.answer.scheduled_next]
    unfold scheduleStep at ran
    simp only [ran, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]
    exact ih

theorem failed_after {schedule program count first last}
    (visited : Prefix schedule program count first last)
    {failure : Failure} {afterRead : Machine} {remaining : StepBudget}
    (refused : scheduleStep schedule program last =
      .ok (.Err failure, last.state, afterRead, remaining)) :
    atLoop schedule program first = .ok (.Err failure, last.state) := by
  rw [follow_prefix visited]
  unfold atLoop
  rw [run_next.answer.scheduled_next]
  unfold scheduleStep at refused
  simp [refused, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Std.uncurry_apply_pair]

theorem refused_after {schedule program count first last} (visited : Prefix schedule program count first last)
    {failure : Failure}
    (refused : scheduleStep schedule program last =
      .ok (.Err failure, last.state, last.machine, last.budget)) :
    atLoop schedule program first = .ok (.Err failure, last.state) :=
  failed_after visited refused

theorem cancelled_after {schedule program count first last}
    (visited : Prefix schedule program count first last)
    (site : Site) (body : Machine → StepBudget → Result StepResult)
    (atGuard : scheduleStep schedule program last =
      Instructions.guarded (schedule last.machine.pc) last.state program last.machine last.budget site body)
    (cancelled : schedule last.machine.pc last.state.context = .ok true) :
    atLoop schedule program first = .ok (.Err (.Runtime .Cancelled), last.state) :=
  refused_after visited (atGuard.trans (guard_cancelled _ _ _ _ _ _ _ cancelled))

theorem exhausted_after {schedule program count first last} (text : PowerDiagnostics.Text)
    (visited : Prefix schedule program count first last)
    (site : Site) (op : Str) (body : Machine → StepBudget → Result StepResult)
    (atGuard : scheduleStep schedule program last =
      Instructions.guarded (schedule last.machine.pc) last.state program last.machine last.budget site body)
    (active : schedule last.machine.pc last.state.context = .ok false)
    (spent : first.budget.remaining.val = count)
    (operation : site.operation.text program = .ok op) :
    atLoop schedule program first = .ok (.Err (.Failure (limit site.span op)), last.state) := by
  have budget := Prefix.remaining visited
  exact refused_after visited (atGuard.trans
    (guard_exhausted text _ _ _ _ _ site op body active (by omega) operation))

theorem finished_after {schedule program count first last}
    (visited : Prefix schedule program count first last)
    {register pc : U32} {site : Site} {value : Value} {done : Machine}
    (atFinish : Instructions.At program last.machine (.Finish register) site)
    (advance : (last.machine.pc + 1#u32 : Result U32) = .ok pc)
    (returned : Machine.take_temp { last.machine with pc } register = .ok (value, done)) :
    atLoop schedule program first = .ok (.Ok value, last.state) := by
  rw [follow_prefix visited]
  unfold atLoop
  rw [run_next.answer.scheduled_next]
  simp only [Instructions.step_finish _ _ _ _ _ atFinish advance,
    Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, returned]

theorem start_scheduled (schedule : Schedule) (program : LinearProgram)
    (s : Evaluation) (m : Machine) (steps : Usize) (budget : StepBudget)
    (machine : Machine.new program (.new _) = .ok m) (initial : StepBudget.new steps = .ok budget) :
    evaluate.answer.scheduled schedule s program steps = atLoop schedule program ⟨s, m, budget⟩ := by
  simp only [evaluate.answer.scheduled_start, machine, initial, Std.bind_ok, atLoop]

theorem scheduled_fixed (state : Evaluation) (program : LinearProgram) (steps : Usize) :
    evaluate.answer.scheduled (fun _ => PowerBudgetExtract.Polls.fixed) state program steps =
      evaluate.answer state program steps := by
  rw [evaluate.answer.scheduled_fixed]

theorem fixed_evaluate_host_aware_from_state :
    OutcomeCall.eval.evaluate_host_aware_from_state.observed PowerBudgetExtract.Polls.fixed =
      OutcomeCall.eval.evaluate_host_aware_from_state := by
  funext state program steps
  simp only [OutcomeCall.eval.evaluate_host_aware_from_state.observed, OutcomeCall.eval.evaluate_host_aware_from_state,
    OutcomeCall.eval.source_eval.evaluate.answer, evaluate.answer.observed_fixed]

end
end Feelite.NestedArithmetic
