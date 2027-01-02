import RangeDiagnostic
import StackDelivery
import BoundaryDivisionProof

namespace Feelite.ProgramDivision

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage
open RestatementView (stored WideReads IsNarrow)
open BoundaryDivisionProof (fitsQuotient)
open ExactOperators (Projection)
open PowerBudgetExtract (Polls)
open PowerBudgetExtract.eval.state (Evaluation)
open ProgramExtract.environment (EvaluationLimits)
open PowerDiagnostics (Text numeric overflow)
open OperandCall.value (Value)
open ProgramExtract
open program (Program)
open evaluation_context (EvaluationContext CancellationSignal)
open feelite.diagnostic (Diagnostic)
open LinearExactExtract.eval.source_eval (evaluate)
open LinearExactExtract.eval.linear (LinearProgram)
open OutcomeCall.eval (evaluate_host_aware_from_state)
open ProgramProof

noncomputable section

def fault (op : Str) (id : Label) (span : Span) (code message : Str) : Diagnostic :=
  ⟨span, .Borrowed code, op, message, id, toStr "DMN-1.6/numeric-semantics"⟩

def ResultAt (op : Str) (id : Label) (span : Span) (kind : DivisionKind) (a b : Number)
    (accept : Number → Prop) (reject : Diagnostic → Prop) : Prop :=
  let q := value (stored a) / value (stored b)
  (value (stored b) = 0 → ∃ d, Reports d op id span (toStr "DIVISION_BY_ZERO") ∧ reject d) ∧
  (value (stored b) ≠ 0 → kind = .Exact → ¬ Terminating q →
    ∃ d, Reports d op id span (toStr "INVALID_NUMBER") ∧ reject d) ∧
  (value (stored b) ≠ 0 → (kind = .Exact → Terminating q) →
    ∃ r, Quotient kind q r ∧
      (fitsQuotient kind q r →
        (Fits 38 r → ∃ n, Holds (stored n) r ∧ (stored n).2 = .Ok () ∧ accept n) ∧
        (¬ Fits 38 r → ∃ d, OutsideRange r d op id span ∧ reject d)) ∧
      (¬ fitsQuotient kind q r → ∃ d, RangeReport d op id span .Overflow ∧ reject d))

def FullAt (op : Str) (k : DivisionKind) (p : Program) (i : Inputs p) (a b : Number) (out : Returned) : Prop :=
  ResultAt op i.source.source_id p.program.origin.span k a b
    (fun n => out = .ok (.Ok (.Value (.Number n))))
    (fun d => out = .ok (.Ok (.NullWithError d)))

def Calculated (op : Str) (span : Span) (kind : DivisionKind) (a b : Number)
    (run : Outcome Value → Prop) : Prop :=
  let q := value (stored a) / value (stored b)
  (value (stored b) = 0 → run (.Err (numeric span op (toStr "DIVISION_BY_ZERO")
    (toStr "a zero divisor has no quotient")))) ∧
  (value (stored b) ≠ 0 → kind = .Exact → ¬ Terminating q →
    run (.Err (numeric span op (toStr "INVALID_NUMBER")
      (toStr "the numeric operation has no valid decimal result")))) ∧
  (value (stored b) ≠ 0 → (kind = .Exact → Terminating q) →
    ∃ r, Quotient kind q r ∧
      (fitsQuotient kind q r → ∃ n, run (.Ok (.Number n)) ∧ Holds (stored n) r) ∧
      (¬ fitsQuotient kind q r → run (.Err (overflow span op))))

def Published (op : Str) (id : Label) (span : Span) (q : ℚ)
    (accept : Number → Prop) (reject : Diagnostic → Prop) : Prop :=
  (Fits 38 q → ∃ n, Holds (stored n) q ∧ (stored n).2 = .Ok () ∧ accept n) ∧
  (¬ Fits 38 q → ∃ d, OutsideRange q d op id span ∧ reject d)

theorem deliver_numeric (text : Text) (projection : Projection)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (limits : EvaluationLimits)
    (take : ProgramTake) (configured : limitsOf p.environment = .ok limits) (polls : Polls)
    (v : Evaluation) (clean : v.warnings.val = [])
    (op : Str) (site : p.program.origin.operation.text p.program = .ok op)
    (run : Outcome Value → Prop)
    (deliver : ∀ reply, run reply →
      evaluate.answer.observed polls (start i ctx limits) p.program limits.steps = .ok (reply, v)) :
    let out := Program.evaluate_with_context.observed polls p none ctx
    (∀ {code msg}, run (.Err (numeric p.program.origin.span op code msg)) →
      ∃ d, Reports d op i.source.source_id p.program.origin.span code ∧ d.message = msg ∧
        out = .ok (.Ok (.NullWithError d))) ∧
    (∀ {q x}, run (.Ok (.Number x)) → Holds (stored x) q →
      (WideReads ∨ IsNarrow x) →
      Published op i.source.source_id p.program.origin.span q
        (fun y => out = .ok (.Ok (.Value (.Number y))))
        (fun d => out = .ok (.Ok (.NullWithError d)))) := by
  let s := start i ctx limits
  have link := returned take polls p i ctx limits configured
  have report {code msg : Str}
      (bad : StackDelivery.reports v.warnings (evaluate_host_aware_from_state.observed polls s p.program limits.steps)
        (numeric p.program.origin.span op code msg)) :
      ∃ d, Reports d op i.source.source_id p.program.origin.span code ∧ d.message = msg ∧
        Program.evaluate_with_context.observed polls p none ctx = .ok (.Ok (.NullWithError d)) := by
    have error : evaluate_host_aware_from_state.observed polls s p.program limits.steps =
        .ok (.Ok (.NullWithError (fault op none p.program.origin.span code msg))) := by
      simpa only [OutcomeDelivery.withError, clean, List.length_nil, ↓reduceIte, fault] using bad.1
    exact ⟨fault op i.source.source_id p.program.origin.span code msg, ⟨rfl, rfl, rfl, rfl⟩, rfl, link.2.1 _ error⟩
  refine ⟨fun {_ _} err => report (StackDelivery.failed (deliver _ err)), ?_⟩
  intro q x run held reads
  have done := deliver _ run
  constructor
  · intro publicFit
    have tag := ExactStack.classifies held
    have valid := (ExactOperators.publish projection text p.program.origin.span op x held reads).1 publicFit
    have ok := StackDelivery.accepted site done valid
    refine ⟨x, held, tag.mpr publicFit, link.1 _ ?_⟩
    simpa only [StackDelivery.success, clean, List.length_nil, ↓reduceIte] using ok.1
  · intro large
    obtain ⟨why, _, allowed, issue⟩ :=
      ExactStack.explanation projection text p.program.origin.span op x q held large reads
    obtain ⟨d, fields, message, out⟩ := report (StackDelivery.refused site done issue)
    exact ⟨d, ⟨why, allowed, fields.range message⟩, out⟩

theorem project_numeric {p : Program} {op : Str} {id : Label} {span : Span} {q : ℚ}
    (yes : Published op id span q
      (fun n => Program.evaluate p = .ok (.Ok (.Value (.Number n))))
      (fun d => Program.evaluate p = .ok (.Ok (.NullWithError d)))) :
    Published op id span q
      (fun n => Program.evaluate p = .ok (.Ok (.Value (.Number n))) ∧
        Program.evaluate_value p = .ok (.Ok (.Number n)))
      (fun d => Program.evaluate p = .ok (.Ok (.NullWithError d)) ∧
        Program.evaluate_value p = .ok (.Err (.Diagnostic d))) := by
  have project := value_only p
  constructor
  · intro small
    obtain ⟨n, stored, tag, out⟩ := yes.1 small
    exact ⟨n, stored, tag, out, project.1 _ out⟩
  · intro large
    obtain ⟨d, fields, out⟩ := yes.2 large
    exact ⟨d, fields, out, project.2.1 _ out⟩

theorem publish (text : Text) (projection : Projection)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (limits : EvaluationLimits)
    (take : ProgramTake) (configured : limitsOf p.environment = .ok limits) (polls : Polls)
    (v : Evaluation) (clean : v.warnings.val = [])
    (op : Str) (site : p.program.origin.operation.text p.program = .ok op)
    (k : DivisionKind) (a b : Number) (run : Outcome Value → Prop)
    (deliver : ∀ reply, run reply →
      evaluate.answer.observed polls (start i ctx limits) p.program limits.steps = .ok (reply, v))
    (result : Calculated op p.program.origin.span k a b run)
    (reads : ∀ x, run (.Ok (.Number x)) → WideReads ∨ IsNarrow x) :
    FullAt op k p i a b (Program.evaluate_with_context.observed polls p none ctx) := by
  obtain ⟨report, emit⟩ := deliver_numeric text projection p i ctx limits take configured polls v clean op site run deliver
  refine ⟨fun zero => ?_, ?_, ?_⟩
  · obtain ⟨d, fields, _, out⟩ := report (result.1 zero)
    exact ⟨d, fields, out⟩
  · intro nz exactMode infinite
    obtain ⟨d, fields, _, out⟩ := report (result.2.1 nz exactMode infinite)
    exact ⟨d, fields, out⟩
  · intro nz finite
    obtain ⟨q, required, yes, no⟩ := result.2.2 nz finite
    refine ⟨q, required, ?_, ?_⟩
    · intro fits
      obtain ⟨x, done, held⟩ := yes fits
      exact emit done held (reads x done)
    · intro outside
      obtain ⟨d, fields, message, out⟩ := report (no outside)
      exact ⟨d, fields.range message, out⟩

def Both (op : Str) (k : DivisionKind) (p : Program) (i : Inputs p) (a b : Number) : Prop :=
  ResultAt op i.source.source_id p.program.origin.span k a b
      (fun n => Program.evaluate p = .ok (.Ok (.Value (.Number n))) ∧
        Program.evaluate_value p = .ok (.Ok (.Number n)))
      (fun d => Program.evaluate p = .ok (.Ok (.NullWithError d)) ∧
        Program.evaluate_value p = .ok (.Err (.Diagnostic d)))

theorem both {op : Str} {k : DivisionKind} {p : Program} {i : Inputs p} {a b : Number}
    (ok : FullAt op k p i a b (Program.evaluate p)) :
    Both op k p i a b := by
  have project := value_only p
  have projectError {fields : Diagnostic → Prop}
      (result : ∃ d, fields d ∧ Program.evaluate p = .ok (.Ok (.NullWithError d))) :
      ∃ d, fields d ∧
        Program.evaluate p = .ok (.Ok (.NullWithError d)) ∧
        Program.evaluate_value p = .ok (.Err (.Diagnostic d)) := by
    obtain ⟨d, fields, out⟩ := result
    exact ⟨d, fields, out, project.2.1 _ out⟩
  refine ⟨fun zero => projectError (ok.1 zero), ?_, ?_⟩
  · intro nz exactMode infinite
    exact projectError (ok.2.1 nz exactMode infinite)
  · intro nz finite
    obtain ⟨q, required, yes, no⟩ := ok.2.2 nz finite
    refine ⟨q, required, ?_, fun large => projectError (no large)⟩
    exact fun fits => project_numeric (p := p) (op := op) (id := i.source.source_id)
      (span := p.program.origin.span) (q := q) (yes fits)

end
end Feelite.ProgramDivision
