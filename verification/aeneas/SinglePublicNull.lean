import SingleNegateRun
import ProgramSource
import StackDelivery

namespace Feelite.ProgramSingle

open Aeneas Aeneas.Std
open ProgramExtract
open ProgramExtract.program (Program)
open ProgramExtract.evaluation_context (EvaluationContext CancellationSignal)
open ProgramProof
open PowerBudgetExtract (Polls)
open PowerBudgetExtract.eval.state (MAX_OPERATION_UNITS)
open OutcomeCall.«syntax».ast (Expr)
open LinearScalarExtract.eval.linear (LinearProgram Operation)
open LinearScalarExtract.eval.source_eval (evaluate run_next)
open LinearScalarExtract.eval.state (StepBudget)

set_option linter.unusedSimpArgs false

noncomputable section

theorem negate_null_context (take : ProgramTake) (lib : CallLowering.Library) (root child : Expr)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (cancelled : Bool)
    (shape : root.kind = .Negate child) (literal : child.kind = .Null)
    (compiled : LinearProgram.lower root = .ok p.program)
    (poll : EvaluationContext.is_cancelled ctx = .ok cancelled) :
    Program.evaluate_with_context p none ctx =
      .ok (if cancelled then .Err .Cancelled else .Ok (.Value .Null)) := by
  have lowered := lower_negate lib root child .Null shape (.inl ⟨literal, rfl⟩)
  have model : p.program = negateProgram root .Null :=
    Result.ok_injective (compiled.symm.trans lowered)
  obtain ⟨n, cost⟩ := units
  have link := returned take Polls.fixed p i ctx n cost
  rw [fixed_program] at link
  cases cancelled with
  | false =>
    have admitted : ∃ budget, StepBudget.spend_step ⟨1000000#usize⟩ (start i ctx n).context =
        .ok (.Ok (), budget) := by
      have enough := Usize.checked_sub_bv_spec 1000000#usize 1#usize
      cases debit : Usize.checked_sub 1000000#usize 1#usize with
      | none =>
        rw [debit] at enough
        scalar_tac
      | some left =>
        refine ⟨⟨left⟩, ?_⟩
        simp only [StepBudget.spend_step, LinearScalarExtract.evaluation_context.EvaluationContext.is_cancelled,
          PowerBudgetExtract.evaluation_context.EvaluationContext.is_cancelled, start, initial,
          poll, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, lift, debit]
    obtain ⟨budget, guard⟩ := admitted
    have calculated := negate_run root .Null (start i ctx n) budget (.Ok .Null) guard rfl rfl
    have evaluated : evaluate.answer.observed Polls.fixed (start i ctx n) p.program =
        .ok (.Ok .Null, start i ctx n) := by
      rw [evaluate.answer.observed_fixed, model]
      exact calculated
    have origin : p.program.origin.operation.text p.program = .ok (toStr "-") := by
      rw [model]
      rfl
    have valid : OutcomeCall.eval.publication.validate .Null p.program.origin.span (toStr "-") =
        .ok (.Ok ()) := by
      simp only [OutcomeCall.eval.publication.validate, PublicationExtract.eval.publication.validate,
        PublicationExtract.value.Value.numeric_domain, Std.bind_ok]
    apply link.1
    simpa only [StackDelivery.success, start, initial, alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.length_nil, ↓reduceIte] using
      (StackDelivery.accepted origin evaluated valid).1
  | true =>
    have guard : StepBudget.spend_step ⟨1000000#usize⟩ (start i ctx n).context =
        .ok (.Err .Cancelled, ⟨1000000#usize⟩) := by
      simp only [StepBudget.spend_step, LinearScalarExtract.evaluation_context.EvaluationContext.is_cancelled,
        PowerBudgetExtract.evaluation_context.EvaluationContext.is_cancelled, start, initial,
        poll, Std.bind_ok, ↓reduceIte]
    apply link.2.2.2
    apply StackDelivery.stopped (poll := Polls.fixed) (next := start i ctx n)
    rw [evaluate.answer.observed_fixed, model]
    exact negate_cancelled root .Null (start i ctx n) _ guard

theorem negate_null_basic (take : ProgramTake) (lib : CallLowering.Library) (root child : Expr)
    (p : Program) (i : Inputs p)
    (shape : root.kind = .Negate child) (literal : child.kind = .Null)
    (compiled : LinearProgram.lower root = .ok p.program)
    (unset : Unset) (view : Viewed (none : Option CancellationSignal))
    (heap : ∃ storage, DefaultStorage = .ok storage) :
    Program.evaluate p = .ok (.Ok (.Value .Null)) ∧ Program.evaluate_value p = .ok (.Ok .Null) := by
  obtain ⟨ctx, made, _, poll⟩ := fresh unset view heap
  have full : Program.evaluate p = .ok (.Ok (.Value .Null)) := by
    simp only [Program.evaluate, made, Std.bind_ok]
    exact negate_null_context take lib root child p i ctx false shape literal compiled poll
  exact ⟨full, (value_only p).1 _ full⟩

end
end Feelite.ProgramSingle
