import DecimalProgram
import ProgramSource
import DecimalDelivery
import ExactPublication
import RestatementView
import Batteries.Tactic.OpenPrivate

namespace Feelite.DecimalLine

open Aeneas Aeneas.Std
open BoundarySpec (Number Classified)
open ExactOperators (Projection)
open PowerBudgetExtract (Polls)
open OutcomeCall.syntax.ast (Expr)
open LinearDecimalExtract.eval.linear (LinearProgram Operation)
open LinearDecimalExtract.eval.source_eval (evaluate)
open ProgramExtract.program (Program)
open ProgramExtract.evaluation_context (EvaluationContext CancellationSignal)
open ProgramProof (Inputs start Unset Viewed DefaultStorage)
open PublicationExtract.eval.publication (validate)
open OperandCall.value (Value)

noncomputable section

def Checks.context : Prop :=
  ProgramProof.SlotsTake →
  Projection →
  ∀ (p : Program) (_i : Inputs p) (root : Expr) (n : Number),
    root.kind = .Number n → LinearProgram.lower root = .ok p.program → Classified (RestatementView.stored n) →
    (RestatementView.stored n).2 = .Ok () →
    ∀ (ctx : EvaluationContext) (reply : Bool), EvaluationContext.is_cancelled ctx = .ok reply →
    let out := Program.evaluate_with_context p none ctx
    match reply with
    | false =>
      (RestatementView.WideReads ∧ RestatementView.WideCopyValue ∨ RestatementView.IsNarrow n) →
      out = .ok (.Ok (.Value (.Number n)))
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
  intro take projection p i root n kind lowered _classified ok ctx reply check
  obtain ⟨fuel, cost⟩ := ProgramProof.units
  let s := start i ctx fuel
  have clean : s.warnings.val = [] := rfl
  rw [DecimalProgram.lowering root n kind] at lowered
  obtain ⟨copied, copiedRun, loweredProgram⟩ := NumberStorageProof.bind_returned lowered
  have shape : p.program = DecimalProgram.literalProgram root.span copied :=
    (Result.ok_injective loweredProgram).symm
  have link := ProgramProof.returned (ProgramProof.program_take_of_slots take) Polls.fixed p i ctx fuel cost
  rw [ProgramProof.fixed_program] at link
  cases reply with
  | true =>
    have run := DecimalProgram.run Polls.fixed s root.span copied true check (by intro h; cases h)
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
    have run := DecimalProgram.run Polls.fixed s root.span n false check (fun _ => copiedRun)
    rw [← shape] at run
    have ran : evaluate.answer.observed Polls.fixed s p.program = .ok (.Ok (.Number n), s) := by
      simpa only [Bool.false_eq_true, ↓reduceIte] using run
    have spelling : p.program.origin.operation.text p.program = .ok (toStr "evaluate") := by rw [shape]; rfl
    have site : p.program.origin.span = root.span := by rw [shape]; rfl
    have reads : RestatementView.WideReads ∨ RestatementView.IsNarrow n :=
      admission.imp And.left id
    have valid : validate (.Number n) p.program.origin.span (toStr "evaluate") = .ok (.Ok ()) := by
      simp only [site, validate, PublicationExtract.value.Value.numeric_domain,
        actual_domain n reads, ok, projection.1, Std.bind_ok]
    have value := (DecimalDelivery.accepted spelling ran valid).1
    exact link.1 (.Number n) (by simpa only [DecimalDelivery.success, clean, List.length_nil, ite_true] using value)

def Returned (p : Program) (n : Number) : Prop :=
  Program.evaluate p = .ok (.Ok (.Value (.Number n))) ∧
  Program.evaluate_value p = .ok (.Ok (.Number n)) ∧
  ∀ (ctx : EvaluationContext) (reply : Bool), EvaluationContext.is_cancelled ctx = .ok reply →
    let out := Program.evaluate_with_context p none ctx
    match reply with
    | false => out = .ok (.Ok (.Value (.Number n)))
    | true => out = .ok (.Err .Cancelled)

theorem returned
    (take : ProgramProof.SlotsTake)
    (projection : Projection)
    (unset : Unset) (view : Viewed (none : Option CancellationSignal))
    (heap : ∃ a, DefaultStorage = .ok a) (p : Program) (i : Inputs p) (root : Expr) (n : Number)
    (kind : root.kind = .Number n) (lowered : LinearProgram.lower root = .ok p.program)
    (classified : Classified (RestatementView.stored n)) (ok : (RestatementView.stored n).2 = .Ok ())
    (narrow : RestatementView.IsNarrow n) :
    Returned p n := by
  have run := context take projection p i root n kind lowered classified ok
  obtain ⟨ctx, made, _, active⟩ := ProgramProof.fresh unset view heap
  have good : Program.evaluate p = .ok (.Ok (.Value (.Number n))) := by
    simp only [Program.evaluate, made, Std.bind_ok]
    exact run ctx false active (.inr narrow)
  refine ⟨good, (ProgramProof.value_only p).1 _ good, ?_⟩
  intro c reply check
  cases reply with
  | false => exact run c false check (.inr narrow)
  | true => exact run c true check

end
end Feelite.DecimalLine

#print axioms Feelite.DecimalLine.context
