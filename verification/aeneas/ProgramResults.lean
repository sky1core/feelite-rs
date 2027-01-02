import RangeDiagnostic
import ProgramArithmeticExecution

namespace Feelite.ProgramProof

open Aeneas Aeneas.Std
open ProgramExtract
open program (Program SourceRecord)
open evaluation_context (EvaluationContext ContextValue)
open environment (Environment EvaluationLimits)
open OutcomeCall.«syntax».ast (Expr)
open OperandCall.value (Value)
open OperandCall.«syntax».ast (Op)
open feelite.diagnostic (Diagnostic)
open PowerBudgetExtract.eval.state (Evaluation)

noncomputable section

open BoundarySpec DecimalStorage
open RestatementView (IsNarrow Run ValidSlots WideCopyValue WideReads stored)
open ExactStack
open ExactOperators (Calls Projection)
open ExactOperators.Checks (symbol operatorName)
open PowerBudgetExtract (Polls)
open LinearExactExtract.eval.source_eval (evaluate)
open LinearExactExtract.eval.linear (LinearProgram)
open OutcomeCall.eval (evaluate_host_aware_from_state)

open feelite.number.render_segments (DigitDomain)
open ProgramExtract.outcome (ValueEvaluationError)

private theorem kernel_canonical :
    Calls → BoundaryArithmeticProof.KernelCanonical
      feelite.feelite_decnum.fixed_exact.normalized.exact_arithmetic := by
  intro calls op a b
  obtain ⟨r, ran, correct⟩ := feelite.Feelite.ExactDecimalArithmeticProof.canonical_holds calls.contracts op a b
  refine ⟨r, ran, ?_⟩
  cases r with
  | Ok d => cases d <;> exact correct
  | Err _ => exact correct

theorem execute : Checks.execute :=
  execute_of_core kernel_canonical

private theorem execution_facts : ExecutionFor ArithmeticFacts :=
  execute_with_facts kernel_canonical

def Computed (id : Label) (span : Span) (o : Operation) (q : ℚ)
    (accept : Number → Prop) (reject : Diagnostic → Prop) : Prop :=
  (Fits 38 q → ∃ n, Holds (stored n) q ∧ Canonical (stored n).1 ∧ (stored n).2 = .Ok () ∧ accept n) ∧
  (¬ Fits 38 q → ∃ why, (Fits 76 q → PublicClassificationSpecIndependent.Allowed q (.Err why)) ∧
    (¬ Fits 76 q → why = .Overflow) ∧
    ∃ d, RangeReport d (operatorName o) id span why ∧ reject d)

abbrev Full (id : Label) (e : Expr) (o : Operation) (a b : Number) (r : Returned) :=
  Computed id e.span o (combined o (RestatementView.value (stored a).1) (RestatementView.value (stored b).1))
    (fun n => r = .ok (.Ok (.Value (.Number n))))
    (fun d => r = .ok (.Ok (.NullWithError d)))

def Checks.computed : Prop :=
  ∀ (_take : ProgramTake) (polls : Polls)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (limits : EvaluationLimits)
    (_configured : limitsOf p.environment = .ok limits)
    {v : Evaluation} {e : Expr} {o : Operation} {a b : Number},
    v.warnings.val = [] →
    Delivered (evaluate.answer.observed polls (start i ctx limits) p.program limits.steps)
      (evaluate_host_aware_from_state.observed polls (start i ctx limits) p.program limits.steps) v e o a b →
    (WideReads ∨ IsNarrow a ∧ IsNarrow b) →
    (WideCopyValue ∨ IsNarrow a ∧ IsNarrow b) →
    ValidSlots v.wide_slots →
    DecimalArithmetic.ArithmeticContent o a b →
    DecimalArithmetic.ArithmeticReadsOutput o a b →
    let returns := (RestatementView.NumberCloneReturns a ∧ RestatementView.NumberCloneReturns b ∧
      (∀ program, LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok program →
        constantReturns program.constants.val 0 ∧ constantReturns program.constants.val 1)) ∧
      DecimalArithmetic.ArithmeticReturns v.wide_slots o a b
    Run returns (Program.evaluate_with_context.observed polls p none ctx)
      (fun r => Full i.source.source_id e o a b (.ok r))

private theorem full_of_published {id : Label} {raw : Evaluated} {inner outer : Returned}
    {v : Evaluation} {e : Expr} {o : Operation} {a b : Number}
    (clean : v.warnings.val = [])
    (fits : Fits 76 (combined o (RestatementView.value (stored a).1) (RestatementView.value (stored b).1)))
    (published : Published raw inner v e o
      (combined o (RestatementView.value (stored a).1) (RestatementView.value (stored b).1)))
    (link : Relates id inner outer) : Full id e o a b outer := by
  obtain ⟨x, _, held, canonical, tag, good, bad⟩ := published
  constructor
  · intro small
    refine ⟨x, held, canonical, tag.mpr small, link.1 _ ?_⟩
    simpa only [StackDelivery.success, clean, List.length_nil, ↓reduceIte] using (good small).1
  · intro outside
    obtain ⟨why, _, allowed, issue⟩ := bad outside
    have failed := issue.1
    simp only [OutcomeDelivery.withError, clean, List.length_nil, ↓reduceIte] at failed
    exact ⟨why, fun _ => allowed, fun beyond => (beyond fits).elim,
      _, (Reports.of_borrowed rfl).range rfl, link.2.1 _ failed⟩

private theorem full_of_overflow {id : Label} {inner outer : Returned}
    {v : Evaluation} {e : Expr} {o : Operation} {a b : Number}
    (clean : v.warnings.val = [])
    (outside : ¬ Fits 76 (combined o (RestatementView.value (stored a).1) (RestatementView.value (stored b).1)))
    (report : StackDelivery.reports v.warnings inner (PowerDiagnostics.overflow e.span (operatorName o)))
    (link : Relates id inner outer) : Full id e o a b outer := by
  constructor
  · rintro ⟨c, s, hc, hs, repr⟩
    exact (outside ⟨c, s, lt_trans hc (by decide : (10 : ℕ)^38 < 10^76),
      le_trans hs (by decide), repr⟩).elim
  · intro _
    have failed := report.1
    simp only [OutcomeDelivery.withError, clean, List.length_nil, ↓reduceIte] at failed
    exact ⟨.Overflow, fun fits => (outside fits).elim, fun _ => rfl,
      _, (Reports.of_borrowed rfl).range rfl, link.2.1 _ failed⟩

private theorem full_of_facts {id : Label} {raw : Evaluated} {inner outer : Returned}
    {v : Evaluation} {e : Expr} {o : Operation} {a b : Number}
    (clean : v.warnings.val = []) (facts : ArithmeticFacts raw inner v e o a b)
    (link : Relates id inner outer) : Full id e o a b outer := by
  simp only [ArithmeticFacts, BoundarySpec.value, ← BoundaryFinalStatementTypes.storage_value_eq] at facts
  rcases facts with ⟨fits, published⟩ | ⟨outside, _, report⟩
  · exact full_of_published clean fits published link
  · exact full_of_overflow clean outside report link

private theorem full_returns {id : Label} {e : Expr} {o : Operation} {a b : Number}
    {r : Returned} (full : Full id e o a b r) : ∃ out, r = .ok out := by
  by_cases small : Fits 38 (combined o (RestatementView.value (stored a).1) (RestatementView.value (stored b).1))
  · obtain ⟨_, _, _, _, outcome⟩ := full.1 small
    exact ⟨_, outcome⟩
  · obtain ⟨_, _, _, _, _, outcome⟩ := full.2 small
    exact ⟨_, outcome⟩

theorem computed : Checks.computed := by
  intro take polls p i ctx limits configured v e o a b clean run reads copies valid content outputReads
  have link := returned take polls p i ctx limits configured
  let q := combined o (RestatementView.value (stored a).1) (RestatementView.value (stored b).1)
  have delivered := run reads copies
  simp only [BoundarySpec.value, ← BoundaryFinalStatementTypes.storage_value_eq] at delivered
  by_cases fits : Fits 76 q
  · have accepted := ((delivered.1 fits content valid).2 outputReads)
    refine ⟨?_, ?_⟩
    · intro r actual
      obtain ⟨inside, insideRun⟩ := inside_of_returned take p i ctx limits configured polls actual
      obtain ⟨raw, rawRun⟩ := engine_of_returned take p i ctx limits configured polls actual
      have published := accepted.1 raw inside rawRun insideRun
      rw [← rawRun, ← insideRun] at published
      simpa only [actual] using full_of_published clean fits published link
    · intro ready
      obtain ⟨raw, rawRun⟩ := (delivered.1 fits content valid).1.2 ready
      obtain ⟨inside, insideRun⟩ := accepted.2 ready
      have published := accepted.1 raw inside rawRun insideRun
      rw [← insideRun] at published
      exact full_returns (full_of_published clean fits published link)
  · have rejected := (delivered.2.2 fits).2
    refine ⟨?_, ?_⟩
    · intro r actual
      obtain ⟨inside, insideRun⟩ := inside_of_returned take p i ctx limits configured polls actual
      have report := rejected.1 inside insideRun
      change StackDelivery.reports v.warnings (.ok inside)
        (PowerDiagnostics.overflow e.span (operatorName o)) at report
      rw [← insideRun] at report
      simpa only [actual] using full_of_overflow clean fits report link
    · intro ready
      obtain ⟨inside, insideRun⟩ := rejected.2 ready.1
      have report := rejected.1 inside insideRun
      change StackDelivery.reports v.warnings (.ok inside)
        (PowerDiagnostics.overflow e.span (operatorName o)) at report
      rw [← insideRun] at report
      exact full_returns (full_of_overflow clean fits report link)

theorem both {id : Label} {e : Expr} {o : Operation} {a b : Number}
    {r : Returned} {short : Projected}
    (ok : Full id e o a b r) (project : Projects r short) :
    Computed id e.span o (combined o (RestatementView.value (stored a).1) (RestatementView.value (stored b).1))
      (fun n => r = .ok (.Ok (.Value (.Number n))) ∧ short = .ok (.Ok (.Number n)))
      (fun d => r = .ok (.Ok (.NullWithError d)) ∧ short = .ok (.Err (.Diagnostic d))) := by
  constructor
  · intro fits
    obtain ⟨x, value, form, tag, output⟩ := ok.1 fits
    exact ⟨x, value, form, tag, output, project.1 _ output⟩
  · intro outside
    obtain ⟨why, allowed, severe, d, fields, output⟩ := ok.2 outside
    exact ⟨why, allowed, severe, d, fields, output, project.2.1 d output⟩

end
end Feelite.ProgramProof
