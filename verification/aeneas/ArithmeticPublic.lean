import ArithmeticPublication
import ArithmeticLayout
import ArithmeticTreeRun
import RangeDiagnostic
import CoreWorld.ExactDecimalArithmeticCanonical

namespace Feelite.NestedArithmetic

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage
open RestatementView (Run StoreReturns ValidSlots IsNarrow WideReads stored)
open ProgramProof (ProgramTake)
open OperandCall.value (Value)
open OutcomeCall.syntax.ast (Expr)
open LinearArithmeticExtract.eval.linear (LinearProgram Site)
open LinearArithmeticExtract.eval.source_eval (Machine evaluate)
open PowerBudgetExtract.eval.state (Evaluation)
open PowerBudgetExtract (Polls)
open ExactOperators (Projection)
open ExactOperators.Checks (operatorName)
open ExactStack (explanation)
open ProgramProof (Label Inputs Unset Viewed DefaultStorage Reports RangeReport OutsideRange)
open ProgramExtract.program (Program)
open ProgramExtract.environment (EvaluationLimits)
open ProgramExtract.evaluation_context (EvaluationContext CancellationSignal)
open feelite.diagnostic (Diagnostic)

noncomputable section

def Answer (id : Label) (e : Expr) (op : Str) (accept : Number → Prop)
    (reject : Diagnostic → Prop) : Expected → Prop
  | .error (span, o) =>
    ∃ d, RangeReport d (operatorName o) id span .Overflow ∧ reject d
  | .ok q =>
    (Fits 38 q → ∃ n, Classified (stored n) ∧ RestatementView.value (stored n).1 = q ∧ (stored n).2 = .Ok () ∧
      (feelite.Feelite.DivisionNormalizeCanonical.Canonical (stored n).1 ∨
        ∃ a, e.kind = .Number a ∧ stored a = stored n) ∧ accept n) ∧
    (¬ Fits 38 q → ∃ d, OutsideRange q d op id e.span ∧ reject d)

def StepLimit (p : Program) (i : Inputs p) (ctx : EvaluationContext) (k : Nat)
    (site : Site) (operation : Str) : Prop :=
  ∃ limits machine final, ProgramProof.limitsOf p.environment = .ok limits ∧ limits.steps.val < k ∧
    Machine.new p.program (.new _) = .ok machine ∧
    let initial := ProgramProof.start i ctx limits
    Exhausted p.program ⟨initial, machine, ⟨limits.steps⟩⟩ final site operation ∧
    evaluate.answer initial p.program limits.steps = .ok (.Err (.Failure (limit site.span operation)), final)

def CompletedCalculation (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (root : Expr) (x : Expected) : Prop :=
  ∃ limits machine out final, ProgramProof.limitsOf p.environment = .ok limits ∧
    Machine.new p.program (.new _) = .ok machine ∧
    let initial := ProgramProof.start i ctx limits
    Completion p.program ⟨initial, machine, ⟨limits.steps⟩⟩ out final ∧
    Stored root final (.ok (out, final)) x

theorem StepLimit.not_completed {p i ctx k site operation root x}
    (stopped : StepLimit p i ctx k site operation) : ¬ CompletedCalculation p i ctx root x := by
  obtain ⟨limits, machine, final, configured, _, initialized, _, refused⟩ := stopped
  rintro ⟨other, first, out, state, otherLimits, otherMachine, completion, _⟩
  cases Result.ok_injective (otherLimits.symm.trans configured)
  cases Result.ok_injective (otherMachine.symm.trans initialized)
  rw [← scheduled_fixed, start_scheduled _ _ _ _ _ _ initialized rfl] at refused
  have equal := Result.ok_injective (completion.returned.symm.trans refused)
  cases completion <;> cases equal

def Public (p : Program) (i : Inputs p) (ctx : EvaluationContext) (root : Expr)
    (k : Nat) (op : Str) (x : Expected) (out : Returned) : Prop :=
  (CompletedCalculation p i ctx root x ∧ Answer i.source.source_id root op
    (fun n => out = .ok (.Ok (.Value (.Number n))))
    (fun d => out = .ok (.Ok (.NullWithError d))) x) ∨
  ∃ site operation d, StepLimit p i ctx k site operation ∧
    Reports d operation i.source.source_id site.span (toStr "RESOURCE_LIMIT") ∧ out = .ok (.Err (.Diagnostic d))

def PublicContent (p : Program) (i : Inputs p) (ctx : EvaluationContext) : Prop :=
  ∀ limits, ProgramProof.limitsOf p.environment = .ok limits →
    let s := ProgramProof.start i ctx limits
    TreeContent p.program s limits.steps ∧
    ∀ n next, evaluate.answer s p.program limits.steps = .ok (.Ok (.Number n), next) →
      IsNarrow n ∨ WideReads

theorem context_stopped (take : ProgramTake) (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (limits : EvaluationLimits) (configured : ProgramProof.limitsOf p.environment = .ok limits)
    (run : evaluate.answer (ProgramProof.start i ctx limits) p.program limits.steps =
      .ok (.Err (.Runtime .Cancelled), ProgramProof.start i ctx limits)) :
    Program.evaluate_with_context p none ctx = .ok (.Err .Cancelled) := by
  have link := ProgramProof.returned take Polls.fixed p i ctx limits configured
  rw [ProgramProof.fixed_program] at link
  rw [fixed_evaluate_host_aware_from_state] at link
  exact link.2.2.2 (deliver rfl run rfl .stop)

private theorem canonical_public {d : PublicClassificationSpec.FixedExactDecimal} (form : Canonical d) :
    feelite.Feelite.DivisionNormalizeCanonical.Canonical d := by
  refine ⟨form.zero, ?_⟩
  intro nonzero unbounded divides
  apply form.reduced nonzero unbounded
  have coeff : feelite.Feelite.DivisionSpec.coefficientValue d.coefficient =
      PublicClassificationSpec.coefficientValue d.coefficient := rfl
  rw [feelite.Feelite.DivisionProof.signedCoefficient, coeff] at divides
  have natural := Int.natAbs_dvd_natAbs.mpr divides
  cases negative : d.negative <;> simpa [negative] using natural

theorem context_published (take : ProgramTake) (projection : Projection) (text : PowerDiagnostics.Text)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (limits : EvaluationLimits)
    (configured : ProgramProof.limitsOf p.environment = .ok limits)
    (root : Expr) (op : Str) (x : Expected) (t : Evaluation)
    (site : p.program.origin = ⟨root.span, .Static op⟩)
    (clean : t.warnings.val = [])
    (outcome : Stored root t (evaluate.answer (ProgramProof.start i ctx limits) p.program limits.steps) x)
    (reads : ∀ n, evaluate.answer (ProgramProof.start i ctx limits) p.program limits.steps =
      .ok (.Ok (.Number n), t) → IsNarrow n ∨ WideReads) :
    Answer i.source.source_id root op
      (fun n => Program.evaluate_with_context p none ctx = .ok (.Ok (.Value (.Number n))))
      (fun d => Program.evaluate_with_context p none ctx = .ok (.Ok (.NullWithError d))) x := by
  have link := ProgramProof.returned take Polls.fixed p i ctx limits configured
  rw [ProgramProof.fixed_program] at link
  rw [fixed_evaluate_host_aware_from_state] at link
  have operation : p.program.origin.operation.text p.program = .ok op := by rw [site]; rfl
  have span : p.program.origin.span = root.span := congrArg (fun s => s.span) site
  match x with
  | .error (where_, o) =>
    have out := link.2.1 _ (deliver clean outcome rfl (.reject _))
    exact ⟨_, (Reports.of_borrowed rfl).range rfl, out⟩
  | .ok q =>
    obtain ⟨n, rep, run⟩ := outcome
    have publicValue := ExactStack.classifies rep.1
    have readable := reads n run
    constructor
    · intro fits
      have valid := (ExactOperators.publish projection text root.span op n rep.1 readable.symm).1 fits
      rw [← span] at valid
      have canonical : feelite.Feelite.DivisionNormalizeCanonical.Canonical (stored n).1 ∨
          ∃ a, root.kind = .Number a ∧ stored a = stored n := by
        rcases rep.2 with form | literal
        · exact .inl (canonical_public form)
        · exact .inr ⟨n, literal, rfl⟩
      have value : RestatementView.value (stored n).1 = q :=
        (BoundaryFinalStatementTypes.storage_value_eq _).trans rep.1.1
      exact ⟨n, rep.1.2, value, publicValue.mpr fits, canonical,
        link.1 _ (deliver clean run (checked operation valid) (.accept (.Number n)))⟩
    · intro large
      obtain ⟨why, _, allowed, issue⟩ := explanation projection text root.span op n q rep.1 large readable.symm
      have valid : PublicationExtract.eval.publication.validate (.Number n) p.program.origin.span op =
          .ok (.Err (ExactStack.rejection root.span op why)) := by rw [span]; exact issue
      have out := link.2.1 _ (deliver clean run (checked operation valid) (.reject _))
      exact ⟨_, ⟨why, allowed, (Reports.of_borrowed rfl).range rfl⟩, out⟩

def CompiledCalculation (root : Expr) (p : Program) : Prop :=
  LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program

def Checks.context : Prop :=
  ProgramProof.SlotsTake →
  ExactNegation.Conversions → ExactOperators.Calls → PowerDiagnostics.Text → Projection →
  ∀ (p : Program) (i : Inputs p) (root : Expr), CompiledCalculation root p →
    ∀ (ctx : EvaluationContext) (reply : Bool) (k : Nat) (op : Str) (x : Expected),
      Calculation root k op x → EvaluationContext.is_cancelled ctx = .ok reply →
      let out := Program.evaluate_with_context p none ctx
      if reply then out = .ok (.Err .Cancelled)
      else k < U32.max → NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
        PublicClassificationPremises.StorageContracts True True → PublicContent p i ctx →
        Run StoreReturns out (fun r => Public p i ctx root k op x (.ok r))

def BasicAnswer (p : Program) (i : Inputs p) (root : Expr) (k : Nat) (op : Str) (x : Expected) : Prop :=
  ((∃ ctx, EvaluationContext.new = .ok ctx ∧
      Run StoreReturns (Program.evaluate p) (fun _ => CompletedCalculation p i ctx root x)) ∧
    Answer i.source.source_id root op
    (fun n => Run StoreReturns (Program.evaluate p) (· = .Ok (.Value (.Number n))) ∧
      Run StoreReturns (Program.evaluate_value p) (· = .Ok (.Number n)))
    (fun d => Run StoreReturns (Program.evaluate p) (· = .Ok (.NullWithError d)) ∧
      Run StoreReturns (Program.evaluate_value p) (· = .Err (.Diagnostic d))) x) ∨
  ∃ ctx site operation d, EvaluationContext.new = .ok ctx ∧ StepLimit p i ctx k site operation ∧
    Reports d operation i.source.source_id site.span (toStr "RESOURCE_LIMIT") ∧
    Run StoreReturns (Program.evaluate p) (· = .Err (.Diagnostic d)) ∧
    Run StoreReturns (Program.evaluate_value p) (· = .Err (.Runtime (.Diagnostic d)))

def Checks.basic : Prop :=
  ProgramProof.SlotsTake →
  ExactNegation.Conversions → ExactOperators.Calls → PowerDiagnostics.Text → Projection →
  Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (i : Inputs p) (root : Expr), CompiledCalculation root p →
    ∀ (k : Nat) (op : Str) (x : Expected), Calculation root k op x → k < U32.max →
    NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
    PublicClassificationPremises.StorageContracts True True →
    (∀ ctx, EvaluationContext.new = .ok ctx → PublicContent p i ctx) →
    BasicAnswer p i root k op x

def Answers (p : Program) (i : Inputs p) (root : Expr) (k : Nat) (op : Str) (x : Expected) : Prop :=
  (NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
    PublicClassificationPremises.StorageContracts True True →
    (∀ ctx, EvaluationContext.new = .ok ctx → PublicContent p i ctx) →
    BasicAnswer p i root k op x) ∧
  ∀ (ctx : EvaluationContext) (reply : Bool), EvaluationContext.is_cancelled ctx = .ok reply →
    let out := Program.evaluate_with_context p none ctx
    match reply with
    | false =>
      NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
      PublicClassificationPremises.StorageContracts True True → PublicContent p i ctx →
      Run StoreReturns out (fun r => Public p i ctx root k op x (.ok r))
    | true => out = .ok (.Err .Cancelled)

def Checks.source : Prop :=
  ProgramProof.SlotsTake →
  ExactNegation.Conversions → ExactOperators.Calls → PowerDiagnostics.Text → Projection →
  Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (i : Inputs p) (root : Expr), CompiledCalculation root p → Source root i.text →
    ∃ k op x, Calculation root k op x ∧ Answers p i root k op x

open ProgramProof (initial_evaluator emptyWideSlots)

private theorem engine_returned (take : ProgramTake) (p : Program) (i : Inputs p)
    (ctx : EvaluationContext) (limits : EvaluationLimits)
    (configured : ProgramProof.limitsOf p.environment = .ok limits)
    {r} (run : Program.evaluate_with_context p none ctx = .ok r) :
    ∃ raw, evaluate.answer (ProgramProof.start i ctx limits) p.program limits.steps = .ok raw := by
  have view := i.borrowed
  unfold Viewed at view
  rw [← ProgramProof.fixed_program] at run
  simp only [Program.evaluate_with_context.observed, Program.run.observed, initial_evaluator,
    core.option.Option.map, view, Std.bind_ok, Std.bind_assoc] at run
  obtain ⟨⟨reply, regs, slots⟩, returned, _⟩ := NumberStorageProof.bind_returned run
  have projection := ProgramProof.host take Polls.fixed p.program none p.environment ctx limits none
    i.callbacks configured rfl i.environment
  change Std.bind (ProgramExtract.eval.evaluate_host_aware.observed Polls.fixed p.program none p.environment
      ctx (.new _) emptyWideSlots) (fun (r, registers, _) => .ok (r, registers)) =
    Std.bind (OutcomeCall.eval.evaluate_host_aware_from_state.observed Polls.fixed (ProgramProof.start i ctx limits) p.program limits.steps)
      (fun r => .ok (r, alloc.vec.Vec.new _)) at projection
  rw [returned, Std.bind_ok] at projection
  obtain ⟨inside, actual, _⟩ := NumberStorageProof.bind_returned projection.symm
  rw [fixed_evaluate_host_aware_from_state] at actual
  unfold OutcomeCall.eval.evaluate_host_aware_from_state at actual
  obtain ⟨raw, evaluated, _⟩ := NumberStorageProof.bind_returned
    (by simpa only [bind_tc_eq] using actual)
  exact ⟨raw, evaluated⟩

private theorem answer_map {id e op x accept reject accept' reject'}
    (h : Answer id e op accept reject x)
    (yes : ∀ n, accept n → accept' n) (no : ∀ d, reject d → reject' d) :
    Answer id e op accept' reject' x := by
  cases x with
  | error failure =>
    obtain ⟨d, report, result⟩ := h
    exact ⟨d, report, no d result⟩
  | ok q =>
    constructor
    · intro fits
      obtain ⟨n, classified, value, publicTag, canonical, result⟩ := h.1 fits
      exact ⟨n, classified, value, publicTag, canonical, yes n result⟩
    · intro outside
      obtain ⟨d, report, result⟩ := h.2 outside
      exact ⟨d, report, no d result⟩

private theorem answer_returns {p : Program} {i : Inputs p} {root : Expr} {ctx k op x}
    {out : Returned} (answer : Public p i ctx root k op x out) :
    ∃ r, out = .ok r := by
  rcases answer with ⟨_, answer⟩ | ⟨_, _, _, _, _, run⟩
  · rcases x with failure | q
    · obtain ⟨_, _, run⟩ := answer
      exact ⟨_, run⟩
    · by_cases fits : Fits 38 q
      · obtain ⟨_, _, _, _, _, run⟩ := answer.1 fits
        exact ⟨_, run⟩
      · obtain ⟨_, _, run⟩ := answer.2 fits
        exact ⟨_, run⟩
  · exact ⟨_, run⟩

theorem context : Checks.context := by
  intro take std calls text projection p i root compiled ctx reply k op x tree signal
  obtain ⟨limits, configured⟩ := ProgramProof.limits_available p.environment
  let s := ProgramProof.start i ctx limits
  have take' : ProgramTake := ProgramProof.program_take_of_slots take
  cases reply with
  | true => exact context_stopped take' p i ctx limits configured (interrupted tree compiled s limits.steps signal)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro enough storage signStorage content
    obtain ⟨_, _, _, _, _, _, _, _, origin⟩ := lowered_root_plan tree compiled
    have rules := content limits configured
    have validSlots : ValidSlots s.wide_slots := by
      change (0 : Nat) < 8
      decide
    have evaluated := evaluated std calls text tree enough compiled s limits.steps signal validSlots rules.1 storage signStorage
    let out := Program.evaluate_with_context p none ctx
    have publish {result : Outcome Value × Evaluation}
        (ran : evaluate.answer s p.program limits.steps = .ok result) :
        Public p i ctx root k op x out := by
      obtain ⟨reply, final⟩ := result
      have result := evaluated.1 (reply, final) ran
      have clean : final.warnings.val = [] :=
        congrArg (fun state : Evaluation => state.warnings.val) result.2.1
      obtain ⟨machine, initialized, execution⟩ := result.2.2
      rcases execution with ⟨completion, storedResult⟩ | ⟨site, operation, stopped, rfl⟩
      · exact .inl ⟨⟨limits, machine, reply, final, configured, initialized, completion, storedResult⟩,
          context_published take' projection text p i ctx limits configured root op x final origin clean
            (ran.symm ▸ storedResult) (fun n run => rules.2 n final run)⟩
      · let d := limit site.span operation
        have link := ProgramProof.returned take' Polls.fixed p i ctx limits configured
        rw [ProgramProof.fixed_program, fixed_evaluate_host_aware_from_state] at link
        have failed := link.2.2.1 d (deliver clean ran rfl (.failure d))
        obtain ⟨initial, made, _, pc, _⟩ := machine_initial p.program
        have zero : machine.pc.val = 0 := by
          rw [Result.ok_injective (initialized.symm.trans made), pc]
          rfl
        have bounded := stopped.before_guard_count tree compiled zero
        exact .inr ⟨site, operation, ProgramProof.mark i.source.source_id d,
          ⟨limits, machine, final, configured, bounded, initialized, stopped, ran⟩,
          Reports.of_borrowed rfl, failed⟩
    refine ⟨?_, ?_⟩
    · intro answer returned
      obtain ⟨result, ran⟩ := engine_returned take' p i ctx limits configured returned
      rw [← returned]
      exact publish ran
    · intro returns
      obtain ⟨result, ran⟩ := evaluated.2 returns
      exact answer_returns (publish ran)

open scoped Classical in
private theorem storable_expected {e k op q} (tree : Calculation e k op (.ok q)) : Storable q := by
  have step {e k op x} (tree : Calculation e k op x) :
      ∀ q, x = .ok q → Storable q := by
    induction tree with
    | @number e n _ _ =>
      intro q h
      cases h
      have fits := feelite.Feelite.ExactDecimalArithmeticCanonical.stored_fits (stored n).1
      rw [BoundaryArithmeticProof.value_eq] at fits
      exact fits
    | @sign e child k op x kind subtree ih =>
      intro q h
      cases x with
      | error f => cases h
      | ok v =>
        obtain ⟨c, exp, size, lo, hi, value⟩ := ih v rfl
        cases h
        exact ⟨-c, exp, by simpa using size, lo, hi, by rw [Int.cast_neg, neg_mul, value]⟩
    | @apply e a b op ka kb la lb x y kind lhs rhs ihl ihr =>
      intro q eq
      cases x with
      | error f => cases eq
      | ok v =>
        cases y with
        | error f => cases eq
        | ok w =>
          change (if Fits 76 (combined op v w) then .ok (combined op v w)
            else .error (e.span, op) : Expected) = .ok q at eq
          split at eq
          next fits => cases eq; exact DecimalStorage.capacity fits
          next _ => cases eq
  exact step tree q rfl

private theorem canonical_number {q : ℚ} (fits : Storable q)
    (exponent : PublicClassificationSpec.I64ToI32Contract) :
    ∃ n, Holds (stored n) q ∧ feelite.Feelite.DivisionNormalizeCanonical.Canonical (stored n).1 := by
  obtain ⟨d, value, canonical⟩ := feelite.Feelite.ExactDecimalArithmeticCanonical.canonical_exists fits
  let tag := PublicClassificationProof.orderedClassification 38
    (PublicClassificationSpec.decimalDigits (PublicClassificationSpec.coefficientValue d.coefficient) d.exponent.val)
  refine ⟨RestatementView.encode (d, tag), ?_⟩
  rw [NumberStorageProof.encoded_fields exponent]
  rw [BoundaryArithmeticProof.value_eq] at value
  exact ⟨⟨value, PublicClassificationProof.checked_public (PublicClassificationProof.orderedClassification_checked _ _)⟩,
    canonical_public ⟨canonical.zero, canonical.reduced⟩⟩

private theorem answer_of_expected {root k op x} (tree : Calculation root k op x)
    (id : Label) (exponent : PublicClassificationSpec.I64ToI32Contract) :
    Answer id root op (fun _ => True) (fun _ => True) x := by
  let issue (where_ : Span) (operation : Str) (why : feelite.number.render_segments.DigitDomain) : Diagnostic :=
    ⟨where_, .Borrowed (toStr "NUMBER_OVERFLOW"), operation, ExactStack.reason why, id,
      toStr "DMN-1.6/numeric-semantics"⟩
  have report (where_ : Span) (operation : Str) (why : feelite.number.render_segments.DigitDomain) :
      RangeReport (issue where_ operation why) operation id where_ why :=
    (show Reports (issue where_ operation why) operation id where_ (toStr "NUMBER_OVERFLOW")
      from ⟨rfl, rfl, rfl, rfl⟩).range rfl
  cases x with
  | error which =>
    obtain ⟨span, op⟩ := which
    exact ⟨_, report span (operatorName op) .Overflow, trivial⟩
  | ok q =>
    obtain ⟨n, holds, canonical⟩ := canonical_number (storable_expected tree) exponent
    constructor
    · intro small
      have value : RestatementView.value (stored n).1 = q :=
        (BoundaryFinalStatementTypes.storage_value_eq _).trans holds.1
      exact ⟨n, holds.2, value, (ExactStack.classifies holds).mpr small, .inl canonical, trivial⟩
    · intro large
      cases tag : (stored n).2 with
      | Ok u => cases u; exact (large ((ExactStack.classifies holds).mp tag)).elim
      | Err why => exact ⟨_, ⟨why, tag ▸ ExactStack.allowed holds, report root.span op why⟩, trivial⟩

private theorem project_run {p : Program} {ret : Prop}
    {r : core.result.Result OutcomeCall.outcome.EvaluationOutcome feelite.outcome.RuntimeFailure}
    {short : core.result.Result Value ProgramExtract.outcome.ValueEvaluationError}
    (h : Run ret (Program.evaluate p) (· = r))
    (projects : Program.evaluate p = .ok r → Program.evaluate_value p = .ok short) :
    Run ret (Program.evaluate_value p) (· = short) := by
  constructor
  · intro result ok
    have bound := ok
    unfold Program.evaluate_value at bound
    obtain ⟨out, done, _⟩ := NumberStorageProof.bind_returned (by simpa only [bind_tc_eq] using bound)
    cases h.1 out done
    exact Result.ok_injective (ok.symm.trans (projects done))
  · intro bounded
    obtain ⟨out, done⟩ := h.2 bounded
    cases h.1 out done
    exact ⟨short, projects done⟩

theorem basic : Checks.basic := by
  intro take std calls text projection unset signal heap p i root compiled k op x tree enough
    storage signStorage content
  obtain ⟨ctx, created, _, check⟩ := ProgramProof.fresh unset signal heap
  have equal : Program.evaluate p = Program.evaluate_with_context p none ctx := by
    simp only [Program.evaluate, created, Std.bind_ok]
  have observed := context take std calls text projection p i root compiled ctx false k op x tree check
    enough storage signStorage (content ctx created)
  rw [← equal] at observed
  have mode {r} (seen : Program.evaluate p = .ok r) {expected} (eq : (.ok r : Returned) = .ok expected) :
      Run StoreReturns (Program.evaluate p) (· = expected) :=
    ⟨fun _ r' => Result.ok_injective (r'.symm.trans (seen.trans eq)), fun _ => ⟨_, seen⟩⟩
  by_cases returned : ∃ r, Program.evaluate p = .ok r
  · obtain ⟨r, run⟩ := returned
    rcases observed.1 r run with ⟨completion, answer⟩ | ⟨site, operation, d, stopped, report, result⟩
    · exact .inl ⟨⟨ctx, created, ⟨fun _ _ => completion, fun _ => ⟨r, run⟩⟩⟩, answer_map answer
        (fun n eq => ⟨mode run eq, project_run (mode run eq) ((ProgramProof.value_only p).1 (.Number n))⟩)
        (fun d eq => ⟨mode run eq, project_run (mode run eq) ((ProgramProof.value_only p).2.1 d)⟩)⟩
    · have failed := mode run result
      exact .inr ⟨ctx, site, operation, d, created, stopped, report, failed, project_run failed ((ProgramProof.value_only p).2.2 _)⟩
  · have failed {expected} : Run StoreReturns (Program.evaluate p) (· = expected) :=
      ⟨fun r seen => (returned ⟨r, seen⟩).elim,
        fun stores => (returned (observed.2 stores)).elim⟩
    exact .inl ⟨⟨ctx, created, ⟨fun r run => (returned ⟨r, run⟩).elim, observed.2⟩⟩,
      answer_map (answer_of_expected tree i.source.source_id (signStorage.exponent trivial))
      (fun n _ => ⟨failed, project_run failed ((ProgramProof.value_only p).1 (.Number n))⟩)
      (fun d _ => ⟨failed, project_run failed ((ProgramProof.value_only p).2.1 d)⟩)⟩

theorem source : Checks.source := by
  intro take std calls text projection unset signal heap p i root compiled layout
  obtain ⟨k, op, x, tree, enough⟩ := sufficient layout
  refine ⟨k, op, x, tree,
    basic take std calls text projection unset signal heap p i root compiled k op x tree enough, ?_⟩
  intro ctx reply cancelled
  cases reply with
  | false => exact context take std calls text projection p i root compiled ctx false k op x tree cancelled enough
  | true => exact context take std calls text projection p i root compiled ctx true k op x tree cancelled

end
end Feelite.NestedArithmetic
