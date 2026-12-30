import Batteries.Tactic.OpenPrivate
import BoundarySpec
import StackObservations
import PowerDiagnostics

namespace Feelite.ExactStack

open Aeneas Aeneas.Std
open BoundarySpec
open LinearExactExtract.eval.linear (LinearProgram Site)
open LinearExactExtract.eval.source_eval (step_refusal)
open LinearExactExtract.eval.state (StepBudget)
open PowerBudgetExtract (Poll)
open PowerBudgetExtract.evaluation_context (EvaluationContext)
open private make from PowerDiagnostics

noncomputable section

abbrev guard := StepBudget.spend_step.observed

def enterAt (poll : Poll) (budget : StepBudget) (context : PowerBudgetExtract.evaluation_context.EvaluationContext)
    (site : Site) (program : LinearProgram) : Result (Outcome Unit × StepBudget) :=
  Std.bind (guard poll budget context) (Std.uncurry fun r next =>
    match r with
    | .Ok () => .ok (.Ok (), next)
    | .Err refusal => Std.bind (step_refusal refusal site program) fun failure =>
      .ok (.Err failure, next))

theorem refusal_cancelled (site : Site) (program : LinearProgram) :
    step_refusal .Cancelled site program = .ok (.Runtime .Cancelled) := by
  rfl

abbrev Reply := Bool

def limit (span : Span) (op : Str) : feelite.diagnostic.Diagnostic :=
  ⟨span, .Borrowed (toStr "RESOURCE_LIMIT"), op,
    toStr "evaluated expression limit exceeded", none, toStr ""⟩

theorem diagnostic (text : PowerDiagnostics.Text) (span : Span) (op : Str) :
    Std.bind (feelite.diagnostic.Diagnostic.new
      (core.convert.IntoFrom feelite.alloc.string.String.Insts.CoreConvertFromShared0Str)
      span (toStr "RESOURCE_LIMIT") (toStr "evaluated expression limit exceeded"))
      (fun d => d.at_operation op) = .ok (limit span op) := by
  simp only [make text, feelite.diagnostic.Diagnostic.at_operation, core.convert.IntoFrom.into,
    text.2.1, Std.bind_ok, limit]

theorem refusal_diagnostic (text : PowerDiagnostics.Text) (site : Site) (program : LinearProgram) (op : Str)
    (operation : site.operation.text program = .ok op) :
    step_refusal .Limit site program = .ok (.Failure (limit site.span op)) := by
  simp only [step_refusal, operation, Std.bind_ok]
  rw [← Std.bind_assoc]
  rw [diagnostic text site.span op]
  simp only [Std.bind_ok]
  rfl

abbrev Checked := Result (Outcome Unit × StepBudget)

def Node (budget : StepBudget) (span : Span) (op : Str) (reply : Reply)
    (result : Checked) (next : StepBudget → Prop) (failed : Failure → StepBudget → Prop) : Prop :=
  if reply then
    result = .ok (.Err (.Runtime .Cancelled), budget) ∧ failed (.Runtime .Cancelled) budget
  else
    match Usize.checked_sub budget.remaining 1#usize with
    | none => result = .ok (.Err (.Failure (limit span op)), budget) ∧ failed (.Failure (limit span op)) budget
    | some left => result = .ok (.Ok (), ⟨left⟩) ∧ left.val + 1 = budget.remaining.val ∧ next ⟨left⟩

abbrev Classified (budget : StepBudget) (span : Span) (op : Str) (reply : Reply) (result : Checked) : Prop :=
  Node budget span op reply result (fun _ => True) (fun _ _ => True)

theorem classify (text : PowerDiagnostics.Text) (check : Poll) (budget : StepBudget)
    (ctx : EvaluationContext) (site : Site) (program : LinearProgram) (op : Str) (reply : Reply)
    (operation : site.operation.text program = .ok op) (poll : check ctx = .ok reply) :
    Classified budget site.span op reply (enterAt check budget ctx site program) := by
  cases reply with
  | true =>
    simp only [Node, ite_true, enterAt, guard, StepBudget.spend_step.observed,
      poll, Std.bind_ok, Std.uncurry_apply_pair, refusal_cancelled, and_self]
  | false =>
    have sound := Usize.checked_sub_bv_spec budget.remaining 1#usize
    cases sub : Usize.checked_sub budget.remaining 1#usize with
    | some left =>
      rw [sub] at sound
      have val : left.val = budget.remaining.val - 1 := sound.2.1
      have pos : (1#usize).val ≤ budget.remaining.val := sound.1
      have dec : left.val + 1 = budget.remaining.val := by scalar_tac
      simp only [Node, enterAt, guard, StepBudget.spend_step.observed, poll, Std.bind_ok,
        Bool.false_eq_true, ↓reduceIte, lift, sub, Std.uncurry_apply_pair, dec, and_self]
    | none =>
      simp only [Node, enterAt, guard, StepBudget.spend_step.observed, poll, Std.bind_ok,
        Bool.false_eq_true, ↓reduceIte, lift, sub, Std.uncurry_apply_pair, refusal_diagnostic text site program op operation,
        and_self]

end
end Feelite.ExactStack
