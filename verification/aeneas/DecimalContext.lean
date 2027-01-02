import DecimalProgram
import ProgramSource
import DecimalDelivery
import ExactPublication
import RestatementView
import Batteries.Tactic.OpenPrivate

namespace Feelite.DecimalLine

open Aeneas Aeneas.Std
open BoundarySpec (Number Classified Span)
open ExactOperators (Projection)
open PowerBudgetExtract (Polls)
open OutcomeCall.syntax.ast (Expr)
open LinearDecimalExtract.eval.linear (LinearProgram Operation)
open LinearDecimalExtract.eval.source_eval (evaluate)
open ProgramExtract.program (Program)
open ProgramExtract.environment (EvaluationLimits)
open feelite.outcome (RuntimeFailure)
open OutcomeCall.outcome (EvaluationOutcome)
open ProgramExtract.outcome (ValueEvaluationError)
open ProgramExtract.evaluation_context (EvaluationContext CancellationSignal)
open ProgramProof (Inputs start Unset Viewed DefaultStorage Label limitsOf mark)
open PublicationExtract.eval.publication (validate)
open OperandCall.value (Value)

noncomputable section

def outcome (id : Label) (span : Span) (n : Number) (steps : Usize) :
    core.result.Result EvaluationOutcome RuntimeFailure :=
  match steps.checked_sub 1#usize with
  | none => .Err (.Diagnostic (mark id (DecimalProgram.resourceLimit span)))
  | some _ => .Ok (.Value (.Number n))

def valueOutcome (id : Label) (span : Span) (n : Number) (steps : Usize) :
    core.result.Result Value ValueEvaluationError :=
  match steps.checked_sub 1#usize with
  | none => .Err (.Runtime (.Diagnostic (mark id (DecimalProgram.resourceLimit span))))
  | some _ => .Ok (.Number n)

def Checks.context : Prop :=
  ProgramProof.SlotsTake →
  Projection → PowerDiagnostics.Text →
  ∀ (p : Program) (i : Inputs p) (root : Expr) (n : Number),
    root.kind = .Number n → LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program → Classified (RestatementView.stored n) →
    (RestatementView.stored n).2 = .Ok () →
    ∀ (ctx : EvaluationContext) (reply : Bool), EvaluationContext.is_cancelled ctx = .ok reply →
    ∃ limits, limitsOf p.environment = .ok limits ∧
      let out := Program.evaluate_with_context p none ctx
      match reply with
      | false =>
        (RestatementView.WideReads ∧ RestatementView.WideCopyValue ∨ RestatementView.IsNarrow n) →
        out = .ok (outcome i.source.source_id root.span n limits.steps)
      | true => out = .ok (.Err .Cancelled)

private theorem actual_domain (n : Number)
    (reads : RestatementView.WideReads ∨ RestatementView.IsNarrow n) :
    n.public_domain = .ok (RestatementView.stored n).2 := by
  cases n with
  | Narrow n =>
    cases flags : n.flags <;> simp only [feelite.number.Number.public_domain,
      feelite.number.NarrowFlags.public_domain, RestatementView.stored,
      RestatementView.narrowFields, RestatementView.narrowDomain, flags]
  | Wide p =>
    rcases reads with reads | impossible
    · have read := reads p
      unfold RestatementView.deref at read
      simp only [feelite.number.Number.public_domain, read, Std.bind_ok, RestatementView.stored]
    · exact False.elim impossible

theorem context : Checks.context := by
  intro take projection text p i root n kind lowered _classified ok ctx reply check
  obtain ⟨limits, configured⟩ := ProgramProof.limits_available p.environment
  refine ⟨limits, configured, ?_⟩
  let s := start i ctx limits
  have clean : s.warnings.val = [] := rfl
  rw [DecimalProgram.lowering root n kind] at lowered
  obtain ⟨copied, copiedRun, loweredProgram⟩ := NumberStorageProof.bind_returned lowered
  have shape : p.program = DecimalProgram.literalProgram root.span copied :=
    (Result.ok_injective loweredProgram).symm
  have link := ProgramProof.returned (ProgramProof.program_take_of_slots take) Polls.fixed p i ctx limits configured
  rw [ProgramProof.fixed_program] at link
  cases reply with
  | true =>
    have run := DecimalProgram.run Polls.fixed s text root.span copied limits.steps true check (by intro h; cases h)
    rw [← shape] at run
    exact link.2.2.2 (DecimalDelivery.stopped (by simpa only [ite_true] using run))
  | false =>
    dsimp only
    intro admission
    have copyEq : copied = n := by
      cases n with
      | Narrow narrow =>
        exact Result.ok_injective (copiedRun.symm.trans (DecimalProgram.copy (.Narrow narrow)))
      | Wide pointer =>
        rcases admission with ⟨_, content⟩ | impossible
        · exact (DecimalProgram.copy (.Wide pointer) content).1 copied copiedRun
        · exact False.elim impossible
    subst copied
    have run := DecimalProgram.run Polls.fixed s text root.span n limits.steps false check (fun _ => copiedRun)
    rw [← shape] at run
    cases budget : limits.steps.checked_sub 1#usize with
    | none =>
      have ran : evaluate.answer.observed Polls.fixed s p.program limits.steps =
          .ok (.Err (.Failure (DecimalProgram.resourceLimit root.span)), s) := by
        simpa only [Bool.false_eq_true, ↓reduceIte, budget] using run
      simpa only [outcome, budget] using link.2.2.1 _ (DecimalDelivery.diagnostic ran)
    | some left =>
      have ran : evaluate.answer.observed Polls.fixed s p.program limits.steps = .ok (.Ok (.Number n), s) := by
        simpa only [Bool.false_eq_true, ↓reduceIte, budget] using run
      have spelling : p.program.origin.operation.text p.program = .ok (toStr "evaluate") := by rw [shape]; rfl
      have site : p.program.origin.span = root.span := by rw [shape]; rfl
      have reads : RestatementView.WideReads ∨ RestatementView.IsNarrow n :=
        admission.imp And.left id
      have valid : validate (.Number n) p.program.origin.span (toStr "evaluate") = .ok (.Ok ()) := by
        simp only [site, validate, PublicationExtract.value.Value.numeric_domain,
          actual_domain n reads, ok, projection.1, Std.bind_ok]
      have value := (DecimalDelivery.accepted spelling ran valid).1
      simpa only [outcome, budget] using link.1 (.Number n)
        (by simpa only [DecimalDelivery.success, clean, List.length_nil, ite_true] using value)

def Returned (p : Program) (id : Label) (span : Span) (n : Number) : Prop :=
  ∃ limits, limitsOf p.environment = .ok limits ∧
    Program.evaluate p = .ok (outcome id span n limits.steps) ∧
    Program.evaluate_value p = .ok (valueOutcome id span n limits.steps) ∧
    ∀ (ctx : EvaluationContext) (reply : Bool), EvaluationContext.is_cancelled ctx = .ok reply →
      let out := Program.evaluate_with_context p none ctx
      match reply with
      | false => out = .ok (outcome id span n limits.steps)
      | true => out = .ok (.Err .Cancelled)

theorem returned
    (take : ProgramProof.SlotsTake)
    (projection : Projection) (text : PowerDiagnostics.Text)
    (unset : Unset) (view : Viewed (none : Option CancellationSignal))
    (heap : ∃ a, DefaultStorage = .ok a) (p : Program) (i : Inputs p) (root : Expr) (n : Number)
    (kind : root.kind = .Number n) (lowered : LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program)
    (classified : Classified (RestatementView.stored n)) (ok : (RestatementView.stored n).2 = .Ok ())
    (narrow : RestatementView.IsNarrow n) :
    Returned p i.source.source_id root.span n := by
  have run := context take projection text p i root n kind lowered classified ok
  obtain ⟨ctx, made, _, active⟩ := ProgramProof.fresh unset view heap
  obtain ⟨limits, configured, present⟩ := run ctx false active
  have good : Program.evaluate p = .ok (outcome i.source.source_id root.span n limits.steps) := by
    simp only [Program.evaluate, made, Std.bind_ok]
    exact present (.inr narrow)
  refine ⟨limits, configured, good, ?_, ?_⟩
  · have project := ProgramProof.value_only p
    cases budget : limits.steps.checked_sub 1#usize with
    | none =>
      have fail := project.2.2 (.Diagnostic (mark i.source.source_id (DecimalProgram.resourceLimit root.span)))
      simpa only [valueOutcome, budget] using fail (by simpa only [outcome, budget] using good)
    | some _ =>
      simpa only [valueOutcome, budget] using project.1 (.Number n) (by simpa only [outcome, budget] using good)
  · intro c reply check
    obtain ⟨l, same, report⟩ := run c reply check
    have eq := Result.ok_injective (same.symm.trans configured)
    subst l
    cases reply with
    | false => exact report (.inr narrow)
    | true => exact report

end
end Feelite.DecimalLine

#print axioms Feelite.DecimalLine.context
