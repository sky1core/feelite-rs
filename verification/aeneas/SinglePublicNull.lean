import SingleNegateRun
import ProgramSource
import StackDelivery
import PowerDiagnostics
import Batteries.Tactic.OpenPrivate

namespace Feelite.ProgramSingle

open Aeneas Aeneas.Std
open ProgramExtract
open ProgramExtract.environment (EvaluationLimits)
open ProgramExtract.program (Program)
open ProgramExtract.evaluation_context (EvaluationContext CancellationSignal)
open ProgramProof
open PowerBudgetExtract (Polls)
open OutcomeCall.«syntax».ast (Expr)
open LinearScalarExtract.eval.linear (LinearProgram Operation)
open LinearScalarExtract.eval.source_eval (evaluate run_next)
open LinearScalarExtract.eval.state (StepBudget)
open private make from PowerDiagnostics

set_option linter.unusedSimpArgs false

noncomputable section

def stepLimit (root : Expr) : feelite.diagnostic.Diagnostic :=
  ⟨root.span, .Borrowed (toStr "RESOURCE_LIMIT"), toStr "-",
    toStr "evaluated expression limit exceeded", none, toStr ""⟩

theorem negate_null_context (take : ProgramTake) (lib : CallLowering.Library)
    (text : PowerDiagnostics.Text) (root child : Expr)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (cancelled : Bool)
    (limits : EvaluationLimits) (configured : limitsOf p.environment = .ok limits)
    (shape : root.kind = .Negate child) (literal : child.kind = .Null)
    (compiled : LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program)
    (poll : EvaluationContext.is_cancelled ctx = .ok cancelled) :
    Program.evaluate_with_context p none ctx = .ok
      (if cancelled then .Err .Cancelled
       else if limits.steps.val = 0 then .Err (.Diagnostic (mark i.source.source_id (stepLimit root)))
       else .Ok (.Value .Null)) := by
  have lowered := lower_negate lib root child .Null shape (.inl ⟨literal, rfl⟩)
  have model : p.program = negateProgram root .Null :=
    Result.ok_injective (compiled.symm.trans lowered)
  have link := returned take Polls.fixed p i ctx limits configured
  rw [fixed_program] at link
  cases cancelled with
  | false =>
    have enough := Usize.checked_sub_bv_spec limits.steps 1#usize
    cases debit : Usize.checked_sub limits.steps 1#usize with
    | none =>
      have exhausted : limits.steps.val = 0 := by
        rw [debit] at enough
        scalar_tac
      have guard : StepBudget.spend_step ⟨limits.steps⟩ (start i ctx limits).context =
          .ok (.Err .Limit, ⟨limits.steps⟩) := by
        simp [StepBudget.spend_step, LinearScalarExtract.evaluation_context.EvaluationContext.is_cancelled,
          start, initial, poll, lift, debit]
      have refused : LinearScalarExtract.eval.source_eval.step_refusal .Limit (negateSite root)
          (negateProgram root .Null) = .ok (.Failure (stepLimit root)) := by
        simp only [LinearScalarExtract.eval.source_eval.step_refusal, negateSite, make text, Std.bind_ok,
          feelite.diagnostic.Diagnostic.at_operation, core.convert.IntoFrom.into, text.2.1, stepLimit,
          Operation.text, lift,
          LinearScalarExtract.eval.failure.EvaluationFailure.Insts.CoreConvertFromDiagnostic.from,
          feelite.eval.failure.EvaluationFailure.Insts.CoreConvertFromDiagnostic.from]
      have evaluated : evaluate.answer.observed Polls.fixed (start i ctx limits) p.program limits.steps =
          .ok (.Err (.Failure (stepLimit root)), start i ctx limits) := by
        rw [evaluate.answer.observed_fixed, model]
        exact negate_exhausted root .Null _ limits.steps _ _ guard refused
      simpa only [Bool.false_eq_true, ↓reduceIte, exhausted] using link.2.2.1 _ (StackDelivery.diagnostic evaluated)
    | some left =>
      have enoughSteps : limits.steps.val ≠ 0 := by
        rw [debit] at enough
        scalar_tac
      have guard : StepBudget.spend_step ⟨limits.steps⟩ (start i ctx limits).context =
          .ok (.Ok (), ⟨left⟩) := by
        simp [StepBudget.spend_step, LinearScalarExtract.evaluation_context.EvaluationContext.is_cancelled,
          start, initial, poll, lift, debit]
      have calculated := negate_run root .Null (start i ctx limits) limits.steps _ (.Ok .Null) guard rfl rfl
      have evaluated : evaluate.answer.observed Polls.fixed (start i ctx limits) p.program limits.steps =
          .ok (.Ok .Null, start i ctx limits) := by
        rw [evaluate.answer.observed_fixed, model]
        exact calculated
      have origin : p.program.origin.operation.text p.program = .ok (toStr "-") := by rw [model]; rfl
      have valid : OutcomeCall.eval.publication.validate .Null p.program.origin.span (toStr "-") =
          .ok (.Ok ()) := by
        simp only [OutcomeCall.eval.publication.validate, PublicationExtract.eval.publication.validate,
          PublicationExtract.value.Value.numeric_domain, Std.bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte, enoughSteps]
      apply link.1
      simpa only [StackDelivery.success, start, initial, alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.length_nil,
        ↓reduceIte] using (StackDelivery.accepted origin evaluated valid).1
  | true =>
    have guard : StepBudget.spend_step ⟨limits.steps⟩ (start i ctx limits).context =
        .ok (.Err .Cancelled, ⟨limits.steps⟩) := by
      simp [StepBudget.spend_step, LinearScalarExtract.evaluation_context.EvaluationContext.is_cancelled,
        start, initial, poll]
    simp only [↓reduceIte]
    apply link.2.2.2
    apply StackDelivery.stopped (poll := Polls.fixed) (next := start i ctx limits)
    rw [evaluate.answer.observed_fixed, model]
    exact negate_cancelled root .Null (start i ctx limits) limits.steps _ guard

theorem negate_null_basic (take : ProgramTake) (lib : CallLowering.Library)
    (text : PowerDiagnostics.Text) (root child : Expr) (p : Program) (i : Inputs p)
    (limits : EvaluationLimits) (configured : limitsOf p.environment = .ok limits)
    (shape : root.kind = .Negate child) (literal : child.kind = .Null)
    (compiled : LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program)
    (unset : Unset) (view : Viewed (none : Option CancellationSignal))
    (heap : ∃ storage, DefaultStorage = .ok storage) :
    let error := mark i.source.source_id (stepLimit root)
    if limits.steps.val = 0 then
      Program.evaluate p = .ok (.Err (.Diagnostic error)) ∧
      Program.evaluate_value p = .ok (.Err (.Runtime (.Diagnostic error)))
    else Program.evaluate p = .ok (.Ok (.Value .Null)) ∧ Program.evaluate_value p = .ok (.Ok .Null) := by
  obtain ⟨ctx, made, _, poll⟩ := fresh unset view heap
  have full : Program.evaluate p =
      .ok (if limits.steps.val = 0 then .Err (.Diagnostic (mark i.source.source_id (stepLimit root)))
           else .Ok (.Value .Null)) := by
    simp only [Program.evaluate, made, Std.bind_ok]
    exact negate_null_context take lib text root child p i ctx false limits configured shape literal compiled poll
  by_cases exhausted : limits.steps.val = 0
  · simp only [exhausted, ↓reduceIte] at full ⊢
    exact ⟨full, (value_only p).2.2 _ full⟩
  · simp only [exhausted, ↓reduceIte] at full ⊢
    exact ⟨full, (value_only p).1 _ full⟩

end
end Feelite.ProgramSingle
