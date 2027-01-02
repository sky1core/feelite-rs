import ProgramStart
import NumberStorageProof

namespace Feelite.ProgramProof

open Aeneas Aeneas.Std
open ProgramExtract
open program (Program SourceRecord)
open evaluation_context (EvaluationContext ContextValue)
open environment (Environment EvaluationLimits)
open OutcomeCall.«syntax».ast (ParsedTree)
open LinearExactExtract.eval.linear (LinearProgram)
open OperandCall.value (Value)
open feelite.diagnostic (Diagnostic)
open PowerBudgetExtract.eval.state (Evaluation)

noncomputable section

abbrev Returned := Result (core.result.Result OutcomeCall.outcome.EvaluationOutcome feelite.outcome.RuntimeFailure)
open feelite.outcome (RuntimeFailure)
open OutcomeCall.outcome (EvaluationOutcome)
open ProgramExtract.outcome (ValueEvaluationError)

abbrev Label := Option (feelite.alloc.rcs.arc.Arc Str)

/-- The fields of a diagnostic that the specification fixes. -/
structure Reports (d : Diagnostic) (op : Str) (id : Label) (span : feelite.diagnostic.Span)
    (code : Str) : Prop where
  code_eq : match d.code with
    | .Borrowed s => s = code
    | .Owned s => ∃ h, toStr s h = code
  operation_eq : d.operation = op
  span_eq : d.span = span
  source_eq : d.source_id = id

theorem Reports.of_borrowed {d : Diagnostic} {code : Str} (h : d.code = .Borrowed code) :
    Reports d d.operation d.source_id d.span code := by
  refine ⟨?_, rfl, rfl, rfl⟩
  rw [h]

/-- `d` is `raw` with its source replaced; the message is free. -/
structure ReportsUnder (raw : Diagnostic) (id : Label) (d : Diagnostic) : Prop where
  code_eq : d.code = raw.code
  operation_eq : d.operation = raw.operation
  span_eq : d.span = raw.span
  source_eq : d.source_id = id

def Copied (label : Label) : Prop :=
  ∀ id, label = some id → ProgramExtract.alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone
    ProgramExtract.alloc.alloc.Global.Insts.CoreAllocAllocatorClone id = .ok id

def mark (label : Label) (d : Diagnostic) := { d with source_id := label }

theorem Reports.with_source {d : Diagnostic} {op code : Str} {source : Label}
    {span : feelite.diagnostic.Span} (fields : Reports d op source span code) (id : Label) :
    Reports (mark id d) op id span code :=
  ⟨fields.code_eq, fields.operation_eq, fields.span_eq, rfl⟩

theorem reportsUnder_mark (id : Label) (raw : Diagnostic) : ReportsUnder raw id (mark id raw) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem label (d : Diagnostic) (id : Label) (clone : Copied id) :
    ProgramExtract.diagnostic.Diagnostic.at_source d id = .ok (mark id d) := by
  cases id with
  | none =>
    simp only [ProgramExtract.diagnostic.Diagnostic.at_source, mark,
      ProgramExtract.core.option.Option.Insts.CoreCloneClone.clone,
      feelite.core.option.Option.Insts.CoreCloneClone.clone, Std.bind_ok]
  | some source =>
    simp only [ProgramExtract.diagnostic.Diagnostic.at_source, mark,
      ProgramExtract.core.option.Option.Insts.CoreCloneClone.clone,
      feelite.core.option.Option.Insts.CoreCloneClone.clone, clone source rfl, Std.bind_ok]

structure Inputs (p : Program) where
  source : SourceRecord
  text : Str
  callbacks : Handlers
  record : read p.source = .ok source
  content : read source.text = .ok text
  borrowed : Viewed p.environment
  environment : callbacksOf p.environment = .ok callbacks
  cloned : Copied source.source_id

def start {p : Program} (i : Inputs p) (ctx : EvaluationContext) (limits : EvaluationLimits) : Evaluation :=
  initial ctx (scaleOf p.environment) (modeOf p.environment) i.callbacks limits

theorem compiled_run {T : Type} {e : ParsedTree} {p : Program}
    (compiled : LinearProgram.lower e = .ok p.program) (run : LinearProgram → Result T) :
    (do let program ← LinearProgram.lower e; run program) = run p.program := by
  rw [compiled]
  exact bind_tc_ok _ _

abbrev applySource :=
  Program.run.closure_1.Insts.CoreOpsFunctionFnTupleDiagnosticDiagnostic.call

theorem stamped (p : Program) (i : Inputs p) (d : Diagnostic) :
    applySource p d = .ok (mark i.source.source_id d) := by
  have record := i.record
  unfold read at record
  simp only [applySource, Program.run.closure_1.Insts.CoreOpsFunctionFnTupleDiagnosticDiagnostic.call,
    record, Std.bind_ok, label _ _ i.cloned]

def Relates (id : Label) (inside outside : Returned) : Prop :=
  (∀ v, inside = .ok (.Ok (.Value v)) → outside = .ok (.Ok (.Value v))) ∧
  (∀ d, inside = .ok (.Ok (.NullWithError d)) → outside = .ok (.Ok (.NullWithError (mark id d)))) ∧
  (∀ d, inside = .ok (.Err (.Diagnostic d)) → outside = .ok (.Err (.Diagnostic (mark id d)))) ∧
  (inside = .ok (.Err .Cancelled) → outside = .ok (.Err .Cancelled))

theorem host_result (take : ProgramTake) (polls : PowerBudgetExtract.Polls)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (limits : EvaluationLimits) (configured : limitsOf p.environment = .ok limits)
    (reply : core.result.Result EvaluationOutcome RuntimeFailure)
    (run : OutcomeCall.eval.evaluate_host_aware_from_state.observed polls (start i ctx limits) p.program limits.steps = .ok reply) :
    ∃ slots, ProgramExtract.eval.evaluate_host_aware.observed polls p.program none p.environment
      ctx (.new _) emptyWideSlots = .ok (reply, .new _, slots) := by
  have projected := host take polls p.program none p.environment ctx limits none i.callbacks
    configured rfl i.environment
  change (do
    let (r, registers, _) ← ProgramExtract.eval.evaluate_host_aware.observed polls p.program none
      p.environment ctx (.new _) emptyWideSlots
    .ok (r, registers)) = (do
      let r ← OutcomeCall.eval.evaluate_host_aware_from_state.observed polls (start i ctx limits) p.program limits.steps
      .ok (r, .new _)) at projected
  rw [run, Std.bind_ok] at projected
  obtain ⟨⟨r, regs, slots⟩, actual, same⟩ := NumberStorageProof.bind_returned projected
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective same)
  exact ⟨slots, actual⟩

theorem returned : ProgramTake → ∀ (polls : PowerBudgetExtract.Polls)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (limits : EvaluationLimits), limitsOf p.environment = .ok limits →
    Relates i.source.source_id
      (OutcomeCall.eval.evaluate_host_aware_from_state.observed polls (start i ctx limits) p.program limits.steps)
      (Program.evaluate_with_context.observed polls p none ctx) := by
  intro take polls p i ctx limits configured
  have opt := i.borrowed
  unfold Viewed at opt
  have stamp := stamped p i
  unfold applySource at stamp
  unfold Relates
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (first | intro x h | intro h) <;>
    obtain ⟨_, run⟩ := host_result take polls p i ctx limits configured _ h
  all_goals simp only [Program.evaluate_with_context.observed, Program.run.observed, core.option.Option.map,
    initial_evaluator, opt, run, Std.bind_ok, Std.uncurry_apply_pair, stamp]

abbrev Projected := Result (core.result.Result Value ValueEvaluationError)

def Projects (out : Returned) (short : Projected) : Prop :=
  (∀ v, out = .ok (.Ok (.Value v)) → short = .ok (.Ok v)) ∧
  (∀ d, out = .ok (.Ok (.NullWithError d)) → short = .ok (.Err (.Diagnostic d))) ∧
  (∀ e, out = .ok (.Err e) → short = .ok (.Err (.Runtime e)))

theorem projections (p : Program) :
    Projects (Program.evaluate p) (Program.evaluate_value p) ∧
    ∀ input, Projects (Program.evaluate_prepared p input) (Program.evaluate_prepared_value p input) := by
  constructor
  case' right => intro input
  all_goals
    unfold Projects
    refine ⟨?_, ?_, ?_⟩ <;> intro x h <;>
      first | rw [Program.evaluate_value] | rw [Program.evaluate_prepared_value]
  all_goals
    simp only [h, core.result.Result.map_err, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      ProgramExtract.outcome.EvaluationOutcome.into_value_result,
      OutcomeCall.outcome.EvaluationOutcome.into_value_result,
      ProgramExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleDiagnosticValueEvaluationError.call_once,
      ProgramExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleRuntimeFailureValueEvaluationError.call_once,
      ValueEvaluationError.Diagnostic.constructor, ValueEvaluationError.Runtime.constructor,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]

theorem value_only (p : Program) : Projects (Program.evaluate p) (Program.evaluate_value p) :=
  (projections p).1

end
end Feelite.ProgramProof
