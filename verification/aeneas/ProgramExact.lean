import DivisionEvaluation
import ProgramResults

namespace Feelite.ProgramProof

open Aeneas Aeneas.Std
open ProgramExtract
open program (Program SourceRecord)
open evaluation_context (EvaluationContext ContextValue)
open environment (Environment)
open OutcomeCall.«syntax».ast (Expr)
open OperandCall.value (Value)
open feelite.diagnostic (Diagnostic)
open PowerBudgetExtract.eval.state (Evaluation)

noncomputable section

open BoundarySpec DecimalStorage
open RestatementView (IsNarrow WideCopyValue WideReads Run stored)
open ExactStack
open ExactOperators (Calls Projection)
open ExactOperators.Checks (symbol operatorName)
open PowerBudgetExtract (Polls)
open LinearExactExtract.eval.source_eval (evaluate)
open LinearExactExtract.eval.linear (LinearProgram)
open OutcomeCall.eval (evaluate_host_aware_from_state)

open feelite.number.render_segments (DigitDomain)
open ProgramExtract.outcome (ValueEvaluationError)

open ProgramExtract.evaluation_context (CancellationSignal)
open private execution_facts full_of_facts full_returns kernel_canonical from ProgramResults
open private Feelite.BoundaryCommon.rational_eq_value from BoundaryCommon

theorem signalled (ctx : EvaluationContext) (view : Viewed ctx.signal) (signal : CancellationSignal)
    (present : ctx.signal = some signal) (active : signal.is_cancelled = .ok true) :
    EvaluationContext.is_cancelled ctx = .ok true := by
  unfold Viewed at view
  rw [EvaluationContext.is_cancelled, view]
  simp only [present, Std.bind_ok,
    core.option.Option.is_some_and,
    ProgramExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleShared0CancellationSignalBool.call_once,
    active]

def Quiet (ctx : EvaluationContext) : Prop :=
  ∀ signal, ctx.signal = some signal → CancellationSignal.is_cancelled signal = .ok false

theorem ongoing (ctx : EvaluationContext) (view : Viewed ctx.signal)
    (quiet : Quiet ctx) :
    EvaluationContext.is_cancelled ctx = .ok false := by
  unfold Viewed at view
  rw [EvaluationContext.is_cancelled, view]
  cases found : ctx.signal with
  | none =>
    simp only [Std.bind_ok, core.option.Option.is_some_and]
  | some signal =>
    simp only [Std.bind_ok, core.option.Option.is_some_and,
      ProgramExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleShared0CancellationSignalBool.call_once,
      quiet signal found]

def arithmeticContent (o : Operation) (a b : Number) : Prop :=
  (IsNarrow a ∧ IsNarrow b ∨ WideCopyValue ∧ WideReads) ∧
    ProgramSum.EmptyKernelContent (arithmeticKernel o a b) ∧
    ProgramSum.KernelPublicationReads (arithmeticKernel o a b)

def arithmeticReturns (p : Program) (o : Operation) (a b : Number) : Prop :=
  ConstantReturns p 0 ∧ ConstantReturns p 1 ∧
    ProgramSum.KernelReturnsAt emptyWideSlots (arithmeticKernel o a b)

private def arithmeticLimit (p : Program) (i : Inputs p) (e : Expr) (o : Operation) : Diagnostic :=
  mark i.source.source_id (ExactStack.limit e.span (operatorName o))

def Checks.context : Prop :=
  ProgramTake → Calls → PowerDiagnostics.Text → Projection →
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (reply : Reply)
    (e l r : Expr) (o : Operation) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Binary (symbol o) l r → l.kind = .Number a → r.kind = .Number b →
    EvaluationContext.is_cancelled ctx = .ok reply →
    let out := Program.evaluate_with_context p none ctx
    ∃ limits, limitsOf p.environment = .ok limits ∧
      match reply, Usize.checked_sub limits.steps 1#usize with
      | true, _ => out = .ok (.Err .Cancelled)
      | false, none => out = .ok (.Err (.Diagnostic (arithmeticLimit p i e o)))
      | false, some _ => arithmeticContent o a b →
        Run (arithmeticReturns p o a b) out (fun r => Full i.source.source_id e o a b (.ok r))

def Checks.basic : Prop :=
  ProgramTake → Calls → PowerDiagnostics.Text → Projection →
  Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (i : Inputs p) (e l r : Expr) (o : Operation) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Binary (symbol o) l r → l.kind = .Number a → r.kind = .Number b →
    arithmeticContent o a b →
    let returns := arithmeticReturns p o a b
    ∃ limits, limitsOf p.environment = .ok limits ∧
      match Usize.checked_sub limits.steps 1#usize with
      | none =>
        let d := arithmeticLimit p i e o
        Program.evaluate p = .ok (.Err (.Diagnostic d)) ∧
          Program.evaluate_value p = .ok (.Err (.Runtime (.Diagnostic d)))
      | some _ =>
        Computed i.source.source_id e.span o (combined o (RestatementView.value (stored a).1) (RestatementView.value (stored b).1))
          (fun n => Run returns (Program.evaluate p) (· = .Ok (.Value (.Number n))) ∧
            Run returns (Program.evaluate_value p) (· = .Ok (.Number n)))
          (fun d => Run returns (Program.evaluate p) (· = .Ok (.NullWithError d)) ∧
            Run returns (Program.evaluate_value p) (· = .Err (.Diagnostic d)))

def Checks.observed : Prop :=
  ProgramTake → Calls → PowerDiagnostics.Text → Projection →
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (e l r : Expr) (o : Operation) (a b : Number) (poll : Polls) (reply : Reply),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Binary (symbol o) l r → l.kind = .Number a → r.kind = .Number b →
    poll ctx = .ok reply →
    let out := Program.evaluate_with_context.observed poll p none ctx
    ∃ limits, limitsOf p.environment = .ok limits ∧
      match reply, Usize.checked_sub limits.steps 1#usize with
      | true, _ => out = .ok (.Err .Cancelled)
      | false, none => out = .ok (.Err (.Diagnostic (arithmeticLimit p i e o)))
      | false, some _ => arithmeticContent o a b →
        Run (arithmeticReturns p o a b) out (fun r => Full i.source.source_id e o a b (.ok r))

theorem observed : Checks.observed := by
  intro take calls text projection p i ctx e l r o a b poll reply compiled root lhs rhs check
  have spell : (symbol o).text = .ok (operatorName o) := by cases o <;> rfl
  obtain ⟨limits, configured⟩ := limits_available p.environment
  refine ⟨limits, configured, ?_⟩
  cases reply with
  | true =>
    exact (returned take poll p i ctx limits configured).2.2.2
      (cancelled p i ctx limits poll e l r (symbol o) (operatorName o) a b compiled root lhs rhs spell check)
  | false =>
    cases charged : Usize.checked_sub limits.steps 1#usize
    · exact (returned take poll p i ctx limits configured).2.2.1 _
        (step_refused text p i ctx limits poll e l r (symbol o) (operatorName o) a b compiled root lhs rhs
          spell check charged)
    dsimp only
    rintro ⟨input, content, outputReads⟩
    have reads : IsNarrow a ∧ IsNarrow b ∨ WideReads ∧ WideCopyValue :=
      input.imp id And.symm
    have run := execution_facts calls text projection p i ctx limits e l r o a b poll false check compiled root lhs rhs
    simp only [charged] at run
    have execution := run reads (fun d h => (content d h).1)
      (fun d w h shape => (content d h).2 w shape)
    obtain ⟨checked, returnedInside⟩ := execution.2 outputReads
    have link := returned take poll p i ctx limits configured
    refine ⟨?_, ?_⟩
    · intro r outside
      change Program.evaluate_with_context.observed poll p none ctx = .ok r at outside
      obtain ⟨inside, insideRun⟩ := inside_of_returned take p i ctx limits configured poll outside
      obtain ⟨raw, rawRun⟩ := engine_of_returned take p i ctx limits configured poll outside
      obtain ⟨v, clean, _, facts⟩ := checked raw inside rawRun insideRun
      rw [← insideRun] at facts
      simpa only [outside] using full_of_facts clean facts link
    · intro ready
      obtain ⟨raw, rawRun⟩ := execution.1 ready
      obtain ⟨inside, insideRun⟩ := returnedInside ready
      obtain ⟨v, clean, _, facts⟩ := checked raw inside rawRun insideRun
      rw [← insideRun] at facts
      exact full_returns (full_of_facts clean facts link)

theorem context : Checks.context := by
  intro take calls text projection p i ctx reply e l r o a b compiled root lhs rhs checked
  have run := observed take calls text projection p i ctx e l r o a b Polls.fixed
    reply compiled root lhs rhs checked
  rw [fixed_program] at run
  exact run

private theorem computed_witness (calls : Calls) (id : Label) (span : Span)
    (o : Operation) (a b : Number) (content : arithmeticContent o a b) :
    Computed id span o
      (combined o (RestatementView.value (stored a).1) (RestatementView.value (stored b).1))
      (fun _ => True) (fun _ => True) := by
  let q := combined o (RestatementView.value (stored a).1) (RestatementView.value (stored b).1)
  let diagnostic (why : DigitDomain) : Diagnostic :=
    ⟨span, .Borrowed (toStr "NUMBER_OVERFLOW"), operatorName o, reason why, id,
      toStr "DMN-1.6/numeric-semantics"⟩
  have range (why : DigitDomain) : RangeReport (diagnostic why) (operatorName o) id span why :=
    (Reports.of_borrowed rfl).range rfl
  by_cases fit : Fits 76 q
  · have reads : IsNarrow a ∧ IsNarrow b ∨ WideReads :=
      content.1.imp (fun narrow => narrow) And.right
    have left := BoundaryFinalStatementTypes.operand_of_search calls.digits.search a
      (fun wide => reads.resolve_left (wide ·.1))
    have right := BoundaryFinalStatementTypes.operand_of_search calls.digits.search b
      (fun wide => reads.resolve_left (wide ·.2))
    obtain ⟨result, ran, correct⟩ := kernel_canonical calls o (stored a).1 (stored b).1
    rw [BoundaryArithmeticProof.combined_eq] at correct
    simp only [← BoundaryFinalStatementTypes.storage_value_eq] at correct
    cases result with
    | Err err =>
      cases err
      exact (correct.1 ((BoundaryArithmeticProof.storable_iff q).mpr
        (DecimalStorage.capacity fit))).elim
    | Ok d =>
      have computed : arithmeticKernel o a b = .ok (.Ok d) := by
        unfold arithmeticKernel
        rw [left, right]
        exact ran
      let f := RestatementView.toFixed d
      have value : RestatementView.value f = q :=
        (BoundaryFinalStatementTypes.storage_value_eq _).trans
          ((BoundaryArithmeticProof.value_eq _).symm.trans correct.1)
      have storedFits : Fits 76 (RestatementView.value f) := by rwa [value]
      let storage := ((content.2.1 d computed).1).1
      let library : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts
          (Fits 76 (RestatementView.value f)) :=
        DecimalClassificationProved.storageContracts storage
      obtain ⟨tag, allowed, _, _⟩ := DecimalStoredNumber.storage_selected f (by
        rw [Feelite.BoundaryCommon.rational_eq_value]
        exact library)
      let number := RestatementView.encode (f, tag)
      have fields := NumberStorageProof.encoded_fields (storage.exponent storedFits) f tag
      have held : Holds (stored number) q := by
        change Holds (stored (RestatementView.encode (f, tag))) q
        rw [fields]
        exact ⟨(BoundaryFinalStatementTypes.storage_value_eq _).symm.trans value, allowed⟩
      have normal : Canonical (stored number).1 := by
        change Canonical (stored (RestatementView.encode (f, tag))).1
        rw [fields]
        exact BoundaryArithmeticProof.canonical_of _ correct.2
      refine ⟨fun small => ⟨number, held, normal, (classifies held).2 small, trivial⟩, ?_⟩
      intro large
      cases tagged : (stored number).2 with
      | Ok u => cases u; exact (large ((classifies held).1 tagged)).elim
      | Err why =>
        have allowed := ExactStack.allowed held
        rw [tagged] at allowed
        exact ⟨why, fun _ => allowed, fun beyond => (beyond fit).elim,
          diagnostic why, range why, trivial⟩
  · refine ⟨?_, fun _ => ?_⟩
    · rintro ⟨c, s, hc, hs, repr⟩
      exact (fit ⟨c, s, lt_trans hc (by decide : (10 : ℕ)^38 < 10^76),
        le_trans hs (by decide), repr⟩).elim
    · exact ⟨.Overflow, fun inside => (fit inside).elim, fun _ => rfl,
        diagnostic .Overflow, range .Overflow, trivial⟩

theorem basic : Checks.basic := by
  intro take calls text projection unset signal heap p i e l r o a b compiled root lhs rhs content
  obtain ⟨ctx, made, _, check⟩ := fresh unset signal heap
  obtain ⟨limits, configured, evaluated⟩ :=
    context take calls text projection p i ctx false e l r o a b compiled root lhs rhs check
  have program : Program.evaluate p = Program.evaluate_with_context p none ctx := by
    simp only [Program.evaluate, made, Std.bind_ok]
  rw [← program] at evaluated
  have projects := value_only p
  refine ⟨limits, configured, ?_⟩
  cases charged : Usize.checked_sub limits.steps 1#usize
  · have refusal : Program.evaluate p = .ok (.Err (.Diagnostic (arithmeticLimit p i e o))) := by
      simpa only [charged] using evaluated
    exact ⟨refusal, projects.2.2 _ refusal⟩
  simp only [charged] at evaluated
  have observed := evaluated content
  have of_return {α : Type} {run : Result α} {x : α}
      (returned : run = .ok x) : Run (arithmeticReturns p o a b) run (· = x) :=
    ⟨fun _ actual => Result.ok_injective (actual.symm.trans returned), fun _ => ⟨x, returned⟩⟩
  by_cases found : ∃ result, Program.evaluate p = .ok result
  · obtain ⟨r, returned⟩ := found
    have full : Full i.source.source_id e o a b (.ok r) := observed.1 r returned
    rw [← returned] at full
    have ends := both full projects
    constructor
    · intro fits
      obtain ⟨x, held, normal, tag, detailed, projected⟩ := ends.1 fits
      exact ⟨x, held, normal, tag, of_return detailed, of_return projected⟩
    · intro outside
      obtain ⟨why, allowed, severe, d, fields, detailed, projected⟩ := ends.2 outside
      exact ⟨why, allowed, severe, d, fields, of_return detailed, of_return projected⟩
  · have noProjected : ¬ ∃ r, Program.evaluate_value p = .ok r := by
      rintro ⟨r, returned⟩
      simp only [Program.evaluate_value] at returned
      obtain ⟨out, evaluated, _⟩ := NumberStorageProof.bind_returned returned
      exact found ⟨out, evaluated⟩
    have noReturn {α : Type} {run : Result α} {x : α}
        (failed : ¬ ∃ out, run = .ok out) : Run (arithmeticReturns p o a b) run (· = x) :=
      ⟨fun out eq => (failed ⟨out, eq⟩).elim, fun ready => (found (observed.2 ready)).elim⟩
    have witness := computed_witness calls i.source.source_id e.span o a b content
    constructor
    · intro fits
      obtain ⟨x, held, normal, tag, _⟩ := witness.1 fits
      exact ⟨x, held, normal, tag, noReturn found, noReturn noProjected⟩
    · intro outside
      obtain ⟨why, allowed, severe, d, fields, _⟩ := witness.2 outside
      exact ⟨why, allowed, severe, d, fields, noReturn found, noReturn noProjected⟩

end
end Feelite.ProgramProof

#print axioms Feelite.ProgramProof.fresh
#print axioms Feelite.ProgramProof.limits_available
#print axioms Feelite.ProgramProof.create
#print axioms Feelite.ProgramProof.started
#print axioms Feelite.ProgramProof.step_guard
#print axioms Feelite.ProgramProof.fixed_host
#print axioms Feelite.ProgramProof.fixed_program
#print axioms Feelite.ProgramProof.host
#print axioms Feelite.ProgramProof.label
#print axioms Feelite.ProgramProof.stamped
#print axioms Feelite.ProgramProof.returned
#print axioms Feelite.ProgramProof.value_only
#print axioms Feelite.ProgramProof.execute
#print axioms Feelite.ProgramProof.computed
#print axioms Feelite.ProgramProof.both
#print axioms Feelite.ProgramProof.signalled
#print axioms Feelite.ProgramProof.ongoing
#print axioms Feelite.ProgramProof.observed
#print axioms Feelite.ProgramProof.context
#print axioms Feelite.ProgramProof.basic
#print axioms Feelite.ProgramDivision.result
#print axioms Feelite.ProgramDivision.observed
#print axioms Feelite.ProgramDivision.context
#print axioms Feelite.ProgramDivision.basic
