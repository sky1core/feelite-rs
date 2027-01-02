import AggregateSum
import RankPublication
import RestatementView

namespace Feelite.AggregateRank

open Aeneas Aeneas.Std
open BoundarySpec (Number)
open RestatementView (IsNarrow WideReads)
open OperandCall.value (Value)
open PowerBudgetExtract (Polls)
open PowerBudgetExtract.eval.state (Evaluation)
open ProgramExtract
open program (Program)
open environment (EvaluationLimits)
open evaluation_context (EvaluationContext)
open ProgramProof
open LinearAggregateExtract.eval.source_eval (evaluate)

noncomputable section

def Published (p : Program) (i : Inputs p) (op : Str) (item : Value) (numbers : List Number)
    (out : StackDelivery.Returned) : Prop :=
  match numbers.findSome? ModeLayout.error with
  | none => out = .ok (.Ok (.Value item))
  | some why =>
    Explains numbers why ∧ ∃ d, RangeReport d op i.source.source_id p.program.origin.span why ∧
      out = .ok (.Ok (.NullWithError d))

theorem delivered (take : ProgramTake) (c : AggregateSum.DispatchContracts)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (polls : Polls) (limits : EvaluationLimits)
    (cost : limitsOf p.environment = .ok limits) (state : Evaluation) (clean : state.warnings.val = [])
    (op : Str) (origin : p.program.origin.operation.text p.program = .ok op)
    (item : Value) (numbers : List Number) (contains : RankPublication.Contains item numbers)
    (reads : ∀ n, item = .Number n → IsNarrow n ∨ WideReads)
    (run : evaluate.answer.observed polls (start i ctx limits) p.program limits.steps = .ok (.Ok item, state)) :
    Published p i op item numbers (Program.evaluate_with_context.observed polls p none ctx) := by
  have valid := RankPublication.validated c.backing c.projection c.text item numbers
    p.program.origin.span op contains reads
  unfold Published
  cases domain : numbers.findSome? ModeLayout.error with
  | none =>
    rw [domain] at valid
    exact AggregatePublic.accepted take cost run clean origin valid
  | some why =>
    rw [domain] at valid
    have out := AggregatePublic.semantic_stop take cost clean (StackDelivery.refused origin run valid)
    exact ⟨explains (RankPublication.first_error domain), _, (Reports.of_borrowed rfl).range rfl, out⟩

theorem both {p : Program} {i : Inputs p} {op : Str} {item : Value} {numbers : List Number}
    (publicResult : Published p i op item numbers (Program.evaluate p)) :
    match numbers.findSome? ModeLayout.error with
    | none => Program.evaluate p = .ok (.Ok (.Value item)) ∧ Program.evaluate_value p = .ok (.Ok item)
    | some why =>
      Explains numbers why ∧ ∃ d, RangeReport d op i.source.source_id p.program.origin.span why ∧
        Program.evaluate p = .ok (.Ok (.NullWithError d)) ∧
        Program.evaluate_value p = .ok (.Err (.Diagnostic d)) := by
  unfold Published at publicResult
  cases domain : numbers.findSome? ModeLayout.error with
  | none =>
    rw [domain] at publicResult
    exact ⟨publicResult, (value_only p).1 _ publicResult⟩
  | some why =>
    rw [domain] at publicResult
    obtain ⟨truth, d, fields, out⟩ := publicResult
    exact ⟨truth, d, fields, out, (value_only p).2.1 d out⟩

end
end Feelite.AggregateRank
