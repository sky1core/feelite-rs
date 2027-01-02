import IndexOperand
import IndexPreparedRun
import IndexDelivery
import IndexLiteralRun
import OrderingProgram
import ProgramInvalid
import RangeDiagnostic

namespace Feelite.IndexPublic

open Aeneas Aeneas.Std RestatementView
open OutcomeCall.syntax.ast (Expr ParsedTree)
open PowerBudgetExtract (Polls)
open PowerBudgetExtract.eval.state (Evaluation)
open PowerBudgetExtract.evaluation_context (EvaluationContext)
open LinearIndexExtract.eval.linear (LinearProgram Operation)
open LinearIndexExtract.eval.source_eval (evaluate run_next)
open ProgramExtract.program (Program)
open ProgramExtract.environment (PreparedInput PreparedInputData EvaluationLimits)
open ProgramProof (Inputs read start mark limitsOf Reports ReportsUnder reportsUnder_mark RangeReport OutsideRange Explains explains)
open OrderingEvaluation (Key OperandShape SharedCopy matchesEnv readName Reads missing)
open IndexLowering (IndexShape SelectorScopePop)
open IndexPreparedRun (SelectionContent ExecutionReturns OperandReturns CopyOutcome ReadOutcome selectedReturns afterSteps rejectedStep)
open DecimalStorage (Fits)
open OutcomeCall.Index.eval (evaluate_host_aware_from_state)

noncomputable section


open BoundarySpec (Number Span Outcome Classified)
open OperandCall.value (Value Collection CollectionBacking Entry)
open IndexDelivery (Returned)
open feelite.diagnostic (Diagnostic)
open feelite.number.render_segments (DigitDomain)
open IndexPublicationExtract.eval.publication (validate)
open ProgramProof (Label EmptyMap noWarnings Viewed stamped collect_empty applySource mapping stampFn
  DefaultStorage Unset)
open ProgramExtract.evaluation_context (CancellationSignal)
open ProgramExtract.outcome (ValueEvaluationError)
open private make from PowerDiagnostics

structure Prepared (p : Program) (args : PreparedInput) (data : PreparedInputData) : Prop where
  loaded : read args.backing = .ok data
  same : ∃ env, p.environment = some env ∧ matchesEnv env data = .ok true

structure PublicationLibrary : Prop where
  projection : ExactOperators.Projection
  backing : IndexOperand.Backing
  contextRows : ∀ xs : Collection Entry,
    BinaryExtract.alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global xs.rows = .ok xs.rows.val

def flag : Value → Option DigitDomain
  | .Number n => match (stored n).2 with | .Ok () => none | .Err why => some why
  | .List xs => xs.rows.val.layout.numeric_domain
  | .Context xs => xs.rows.val.layout.numeric_domain
  | _ => none

def Holds : Value → List Number → Prop
  | .Number x, xs => xs = [x]
  | .List c, xs => c.rows.val.rows.val = xs.map Value.Number ∧
      ∀ why, c.rows.val.layout.numeric_domain = some why → ∃ n ∈ xs, (stored n).2 = .Err why
  | _, _ => False

theorem domain (lib : PublicationLibrary) (v : Value) (reads : ReadOutcome (.Ok v)) :
    IndexPublicationExtract.value.Value.numeric_domain v = .ok (flag v) := by
  have backing := lib.backing
  unfold IndexOperand.Backing at backing
  cases v with
  | Number n =>
    have domain : n.public_domain = .ok (stored n).2 := by
      cases n with
      | Narrow n =>
        cases flags : n.flags <;> simp only [feelite.number.Number.public_domain,
          feelite.number.NarrowFlags.public_domain, RestatementView.stored, RestatementView.narrowFields,
          RestatementView.narrowDomain, flags]
      | Wide ptr =>
        have read := (reads.resolve_left id) ptr
        unfold RestatementView.deref at read
        simp only [feelite.number.Number.public_domain, read, Std.bind_ok, RestatementView.stored]
    cases h : (stored n).2 with
    | Ok u =>
      cases u
      simp only [IndexPublicationExtract.value.Value.numeric_domain, flag, domain, h, lib.projection.1, Std.bind_ok]
    | Err why =>
      simp only [IndexPublicationExtract.value.Value.numeric_domain, flag, domain, h, lib.projection.2, Std.bind_ok]
  | List xs | Context xs =>
    simp only [IndexPublicationExtract.value.Value.numeric_domain, flag, BinaryExtract.value.Collection.layout,
      backing, lib.contextRows, Std.bind_ok]
  | _ => rfl

def overflow (span : Span) (why : DigitDomain) : Diagnostic :=
  ⟨span, .Borrowed (toStr "NUMBER_OVERFLOW"), toStr "[", ExactStack.reason why,
    none, toStr "DMN-1.6/numeric-semantics"⟩

theorem validation_rejected (lib : PublicationLibrary) (text : PowerDiagnostics.Text) (span : Span) (v : Value) (why : DigitDomain)
    (bad : flag v = some why) (reads : ReadOutcome (.Ok v)) :
    validate v span (toStr "[") = .ok (.Err (.SemanticStop (overflow span why))) := by
  cases why <;>
    simp only [validate, domain lib v reads, bad, Std.bind_ok, Std.uncurry_apply_pair,
      PublicationExtract.number.DigitDomain.diagnostic_fields, feelite.number.NUMERIC_RANGE_MESSAGE,
      make text, Diagnostic.at_operation, Diagnostic.with_cause, core.convert.IntoFrom.into,
      text.2.1, feelite.eval.failure.semantic_stop, feelite.eval.numeric.NUMERIC_CAUSE,
      overflow, ExactStack.reason]

theorem flagged {v : Value} {xs : List Number} {why : DigitDomain} (holds : Holds v xs)
    (found : flag v = some why) : ∃ n ∈ xs, (stored n).2 = .Err why := by
  cases v <;> simp only [Holds] at holds
  case Number x =>
    subst xs
    cases h : (stored x).2 <;> simp_all [flag]
  case List c => exact holds.2 why found

def Allowed : Outcome Value → Prop
  | .Ok _ | .Err (.SemanticStop _) | .Err (.SubsetStop _) => True
  | .Err (.Failure d) => d.code = .Borrowed (toStr "RESOURCE_LIMIT")
  | _ => False

variable {p : Program} {input : PreparedInput} {data : PreparedInputData}

theorem prepared_invalid (take : ProgramProof.SlotsTake) (i : Inputs p) (empty : EmptyMap p) (ctx : EvaluationContext)
    (limits : EvaluationLimits) (configured : limitsOf p.environment = .ok limits) (ready : Prepared p input data)
    (d : Diagnostic) (bad : evaluate_host_aware_from_state.observed Polls.fixed
      { start i ctx limits with input := some data.slots } p.program limits.steps = .ok (.Ok (.Invalid noWarnings d))) :
    Program.evaluate_with_context.observed Polls.fixed p (some input) ctx =
      .ok (.Ok (.Invalid noWarnings (mark i.source.source_id d))) := by
  obtain ⟨loaded, env, bound, same⟩ := ready
  have link := OrderingEvaluation.host_with (polls := Polls.fixed) i ctx limits take configured loaded
  have opt := i.borrowed
  obtain ⟨it, create, collected⟩ := collect_empty empty
  have stamp := stamped p i d
  unfold applySource at stamp
  unfold mapping stampFn at collected
  unfold stampFn at create
  unfold ProgramProof.read at loaded
  unfold Viewed at opt
  rw [bound] at opt link
  simp only [show ProgramExtract.number.WideSlots.Insts.CoreDefaultDefault.default =
    .ok ProgramProof.emptyWideSlots from rfl, bind_tc_eq, Std.bind_ok, bad] at link
  obtain ⟨⟨reply, registers, slots⟩, ran, pair⟩ := NumberStorageProof.bind_returned link
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective pair)
  unfold matchesEnv at same
  simp only [Program.evaluate_with_context.observed, Program.run.observed, opt, core.option.Option.is_some_and,
    Program.run.closure.Insts.CoreOpsFunctionFnOnceTupleShared4EnvironmentBool.call_once,
    Program.run.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared4PreparedInputShared5ArcPreparedInputData.call_once,
    core.option.Option.map, loaded, same, ↓reduceIte,
    ProgramProof.initial_evaluator, ran, Std.bind_ok, Std.uncurry_apply_pair, stamp, bound, bind_tc_ok,
    alloc.vec.IntoIteratorVec.into_iter]
  erw [Std.bind_ok, create, Std.bind_ok, collected, Std.bind_ok, Std.bind_ok]
  rfl

theorem invalid (d : Diagnostic) (bad : Program.evaluate_prepared p input =
    .ok (.Ok (.Invalid noWarnings d))) :
    Program.evaluate_prepared_value p input = .ok (.Err (.Diagnostic d)) := by
  simp only [Program.evaluate_prepared_value, bad, core.result.Result.map_err, Std.bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, ProgramExtract.outcome.EvaluationOutcome.into_value_result,
    OutcomeCall.outcome.EvaluationOutcome.into_value_result,
    ProgramExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleDiagnosticValueEvaluationError.call_once,
    ProgramExtract.outcome.ValueEvaluationError.Diagnostic.constructor, bind_tc_ok]

def InputsAt (data : PreparedInputData) {root : ParsedTree}
    (f : IndexPreparedRun.Form root) (arg sel : Outcome Value) : Prop :=
  OrderingEvaluation.Leaf (some data.slots) f.receiver arg ∧
  ∀ items, arg = .Ok (.List items) → OrderingEvaluation.Leaf (some data.slots) f.query sel

def Report (span : Span) (id : Label) (accept : Value → Prop) (invalid semantic failure : Diagnostic → Prop) :
    Outcome Value → Prop
  | .Ok v =>
    match flag v with
    | none => accept v
    | some why => (∀ xs, Holds v xs → Explains xs why) ∧
        ∃ d, RangeReport d (toStr "[") id span why ∧ semantic d
  | .Err (.SubsetStop raw) =>
    ∃ d, ReportsUnder raw id d ∧ invalid d
  | .Err (.SemanticStop raw) =>
    ∃ d, ReportsUnder raw id d ∧ semantic d
  | .Err (.Failure raw) =>
    ∃ d, ReportsUnder raw id d ∧ failure d
  | _ => False

def FullReturn (returns : Prop) (span : Span) (id : Label) (out : ProgramProof.Returned) : Outcome Value → Prop :=
  Report span id
    (fun v => Run returns out (· = .Ok (.Value v)))
    (fun d => Run returns out (· = (.Ok (.Invalid noWarnings d))))
    (fun d => Run returns out (· = (.Ok (.NullWithError d))))
    (fun d => Run returns out (· = .Err (.Diagnostic d)))

def BothReturns (returns : Prop) (p : Program) (input : PreparedInput) (id : Label) : Outcome Value → Prop :=
  Report p.program.origin.span id
    (fun v => Run returns (Program.evaluate_prepared p input) (· = .Ok (.Value v)) ∧
      Run returns (Program.evaluate_prepared_value p input) (· = .Ok v))
    (fun d => Run returns (Program.evaluate_prepared p input) (· = (.Ok (.Invalid noWarnings d))) ∧
      Run returns (Program.evaluate_prepared_value p input) (· = (.Err (.Diagnostic d))))
    (fun d => Run returns (Program.evaluate_prepared p input) (· = (.Ok (.NullWithError d))) ∧
      Run returns (Program.evaluate_prepared_value p input) (· = (.Err (.Diagnostic d))))
    (fun d => Run returns (Program.evaluate_prepared p input) (· = .Err (.Diagnostic d)) ∧
      Run returns (Program.evaluate_prepared_value p input) (· = .Err (.Runtime (.Diagnostic d))))

def NumericReturn (returns : Prop) (p : Program) (input : PreparedInput) (id : Label) (r : Outcome Value) : Prop :=
  ∀ n v, r = .Ok (.Number n) → stored n = v → Classified v →
    (Fits 38 (RestatementView.value v.1) →
      ∃ b, stored b = v ∧
        Run returns (Program.evaluate_prepared p input) (· = (.Ok (.Value (.Number b)))) ∧
        Run returns (Program.evaluate_prepared_value p input) (· = (.Ok (.Number b)))) ∧
    (¬ Fits 38 (RestatementView.value v.1) →
      ∃ d, OutsideRange (RestatementView.value v.1) d (toStr "[") id p.program.origin.span ∧
        Run returns (Program.evaluate_prepared p input) (· = (.Ok (.NullWithError d))) ∧
        Run returns (Program.evaluate_prepared_value p input) (· = (.Err (.Diagnostic d))))

private theorem prepared_returns (take : ProgramProof.SlotsTake)
    (i : Inputs p) (ctx : EvaluationContext) (limits : EvaluationLimits) (configured : limitsOf p.environment = .ok limits)
    (ready : Prepared p input data) {reply}
    (done : Program.evaluate_with_context.observed Polls.fixed p (some input) ctx = .ok reply) :
    ∃ raw, evaluate.answer.observed Polls.fixed {start i ctx limits with input := some data.slots}
      p.program limits.steps = .ok raw := by
  obtain ⟨loaded, env, bound, same⟩ := ready
  have view := i.borrowed
  unfold Viewed at view
  have link := OrderingEvaluation.host_with (polls := Polls.fixed) i ctx limits take configured loaded
  unfold ProgramProof.read at loaded
  unfold matchesEnv at same
  rw [bound] at view link
  simp only [Program.evaluate_with_context.observed, Program.run.observed, ProgramProof.initial_evaluator,
    core.option.Option.is_some_and,
    Program.run.closure.Insts.CoreOpsFunctionFnOnceTupleShared4EnvironmentBool.call_once,
    Program.run.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared4PreparedInputShared5ArcPreparedInputData.call_once,
    core.option.Option.map, loaded, same, bound, view, ↓reduceIte, bind_tc_eq,
    Std.bind_ok, Std.bind_assoc] at done
  obtain ⟨returned, executed, _⟩ := NumberStorageProof.bind_returned done
  simp only [show ProgramExtract.number.WideSlots.Insts.CoreDefaultDefault.default =
    .ok ProgramProof.emptyWideSlots from rfl, bind_tc_eq, Std.bind_ok, executed] at link
  obtain ⟨r, result, _⟩ := NumberStorageProof.bind_returned link.symm
  unfold evaluate_host_aware_from_state.observed at result
  obtain ⟨raw, ran, _⟩ := NumberStorageProof.bind_returned result
  exact ⟨raw, ran⟩

theorem delivered (take : ProgramProof.SlotsTake) (lib : PublicationLibrary) (text : PowerDiagnostics.Text)
    (i : Inputs p) (empty : EmptyMap p) (ctx : EvaluationContext)
    (limits : EvaluationLimits) (configured : limitsOf p.environment = .ok limits) (ready : Prepared p input data)
    (origin : p.program.origin.operation.text p.program = .ok (toStr "["))
    (r : Outcome Value) (h : Allowed r) (reads : ReadOutcome r)
    {returns : Prop}
    (run : Run returns
      (evaluate.answer.observed Polls.fixed {start i ctx limits with input := some data.slots} p.program limits.steps)
      (· = (r, {start i ctx limits with input := some data.slots}))) :
    FullReturn returns p.program.origin.span i.source.source_id
      (Program.evaluate_with_context p (some input) ctx) r := by
  obtain ⟨env, bound, same⟩ := ready.same
  have transfer := OrderingEvaluation.prepared (polls := Polls.fixed) i ctx limits take configured bound ready.loaded same
  rw [← ProgramProof.fixed_program]
  let s := {start i ctx limits with input := some data.slots}
  have publication {expected}
      (deliver : evaluate.answer.observed Polls.fixed s p.program limits.steps = .ok (r, s) →
        Program.evaluate_with_context.observed Polls.fixed p (some input) ctx = .ok expected) :
      Run returns (Program.evaluate_with_context.observed Polls.fixed p (some input) ctx) (· = expected) := by
    constructor
    · intro reply done
      obtain ⟨raw, ran⟩ := prepared_returns take i ctx limits configured ready done
      have result := deliver (run.1 raw ran ▸ ran)
      exact Result.ok_injective (done.symm.trans result)
    · intro returned
      obtain ⟨raw, ran⟩ := run.2 returned
      exact ⟨_, deliver (run.1 raw ran ▸ ran)⟩
  cases r with
  | Err e =>
    cases e with
    | SemanticStop d =>
      refine ⟨mark i.source.source_id d, reportsUnder_mark i.source.source_id d, publication ?_⟩
      intro executed
      exact transfer.2.1 d (IndexDelivery.failed executed).1
    | SubsetStop d =>
      refine ⟨mark i.source.source_id d, reportsUnder_mark i.source.source_id d, publication ?_⟩
      intro executed
      exact prepared_invalid take i empty ctx limits configured ready d (IndexDelivery.failed executed).1
    | Failure d =>
      refine ⟨mark i.source.source_id d, reportsUnder_mark i.source.source_id d, publication ?_⟩
      intro executed
      exact transfer.2.2.1 d (IndexDelivery.diagnostic executed)
    | Runtime => contradiction
  | Ok v =>
    simp only [FullReturn, Report]
    cases check : flag v with
    | none =>
      have valid : validate v p.program.origin.span (toStr "[") = .ok (.Ok ()) := by
        simp only [validate, domain lib v reads, check, Std.bind_ok]
      exact publication (fun executed => transfer.1 v (IndexDelivery.accepted origin executed valid).1)
    | some why =>
      let d := overflow p.program.origin.span why
      have fields : Reports d (toStr "[") d.source_id p.program.origin.span (toStr "NUMBER_OVERFLOW") :=
        Reports.of_borrowed rfl
      refine ⟨fun _ holds => explains (flagged holds check), mark i.source.source_id d,
        (fields.with_source i.source.source_id).range rfl, publication ?_⟩
      intro executed
      exact transfer.2.1 _ (IndexDelivery.refused origin executed
        (validation_rejected lib text _ v why check reads)).1

private theorem projectRun {returns : Prop}
    {reply : core.result.Result OutcomeCall.outcome.EvaluationOutcome feelite.outcome.RuntimeFailure}
    {value : core.result.Result Value ValueEvaluationError}
    (full : Run returns (Program.evaluate_prepared p input) (· = reply))
    (projection : Program.evaluate_prepared p input = .ok reply → Program.evaluate_prepared_value p input = .ok value) :
    Run returns (Program.evaluate_prepared_value p input) (· = value) := by
  constructor
  · intro v returned
    have bound := returned
    rw [Program.evaluate_prepared_value] at bound
    obtain ⟨r, ran, _⟩ := NumberStorageProof.bind_returned bound
    exact Result.ok_injective (returned.symm.trans (projection (full.1 r ran ▸ ran)))
  · intro required
    obtain ⟨r, ran⟩ := full.2 required
    exact ⟨_, projection (full.1 r ran ▸ ran)⟩

theorem both {id : Label} {r : Outcome Value} {returns : Prop}
    (full : FullReturn returns p.program.origin.span id (Program.evaluate_prepared p input) r) :
    BothReturns returns p input id r := by
  have project := (ProgramProof.projections p).2 input
  cases r with
  | Ok v =>
    simp only [BothReturns, FullReturn, Report] at full ⊢
    cases check : flag v <;> rw [check] at full
    · exact ⟨full, projectRun full (project.1 v)⟩
    · obtain ⟨truth, d, fields, bad⟩ := full
      exact ⟨truth, d, fields, bad, projectRun bad (project.2.1 d)⟩
  | Err e =>
    cases e with
    | SemanticStop =>
      obtain ⟨d, fields, bad⟩ := full
      exact ⟨d, fields, bad, projectRun bad (project.2.1 d)⟩
    | SubsetStop =>
      obtain ⟨d, fields, bad⟩ := full
      exact ⟨d, fields, bad, projectRun bad (invalid d)⟩
    | Failure =>
      obtain ⟨d, fields, bad⟩ := full
      exact ⟨d, fields, bad, projectRun bad (project.2.2 (.Diagnostic d))⟩
    | Runtime => exact False.elim full

theorem numeric {id : Label} {r : Outcome Value} {returns : Prop}
    (h : BothReturns returns p input id r) : NumericReturn returns p input id r := by
  intro n v eq value classified
  subst r
  subst v
  have rational : BoundarySpec.value (stored n) = RestatementView.value (stored n).1 := by
    rw [BoundarySpec.value, BoundaryCommon.valueOf_eq]
    unfold RestatementView.value RestatementView.coefficientValue PublicClassificationSpec.coefficientValue
    cases (stored n).1.negative <;> simp
  have truth := ExactStack.classifies ⟨rational, classified⟩
  simp only [BothReturns, Report, flag] at h
  cases err : (stored n).2 with
  | Ok u =>
    cases u
    rw [err] at h
    exact ⟨fun _ => ⟨n, rfl, h⟩, fun bad => False.elim (bad (truth.mp err))⟩
  | Err why =>
    rw [err] at h
    obtain ⟨_, d, fields, out⟩ := h
    exact ⟨fun good => False.elim (by rw [truth.mpr good] at err; contradiction),
      fun _ => ⟨d, ⟨why, err ▸ ExactStack.allowed ⟨rational, classified⟩, fields⟩, out⟩⟩

theorem allowed_answer (r : Expr) (operation : Str) (items : Collection Value) (v : Value) :
    Allowed (IndexOperand.answer r operation (IndexOperand.rows items).val v) := by
  cases v <;> simp only [IndexOperand.answer, IndexOperand.invalid, IndexOperand.reject] <;> try trivial
  split
  · split <;> trivial
  · trivial

private theorem leaf_allowed {inputs : Option OrderingEvaluation.Slots} {e : Expr} {r : Outcome Value}
    (leaf : OrderingEvaluation.Leaf inputs e r) : Allowed r := by
  cases leaf with
  | host _ _ _ value _ _ _ => cases value <;> trivial
  | _ => trivial

private theorem result_allowed {root : ParsedTree} (f : IndexPreparedRun.Form root)
    (arg sel : Outcome Value) (inputs : InputsAt data f arg sel) : Allowed (f.result sel arg) := by
  cases arg with
  | Err e => exact leaf_allowed inputs.1
  | Ok v =>
    cases v with
    | List items =>
      cases sel with
      | Err e => exact leaf_allowed (inputs.2 items rfl)
      | Ok v => exact allowed_answer f.query (toStr "[") items v
    | _ => trivial

private theorem leaf_shape {inputs : Option OrderingEvaluation.Slots} {e : Expr} {r : Outcome Value}
    (leaf : OrderingEvaluation.Leaf inputs e r) : ∃ shape : OperandShape, e.kind = shape.kind := by
  cases leaf with
  | null kind => exact ⟨.null, kind⟩
  | boolean b kind => exact ⟨.boolean b, kind⟩
  | number n kind => exact ⟨.number n, kind⟩
  | host slot key _ _ kind _ _ => exact ⟨.input slot key, kind⟩

def preparedState (i : Inputs p) (data : PreparedInputData) (ctx : EvaluationContext) (limits : EvaluationLimits) :
    Evaluation :=
  {start i ctx limits with input := some data.slots}

def selectedOutcome (i : Inputs p) (data : PreparedInputData) (ctx : EvaluationContext)
    (limits : EvaluationLimits) {root : ParsedTree} (f : IndexPreparedRun.Form root) (arg sel : Outcome Value) :
    Outcome Value :=
  (afterSteps (preparedState i data ctx limits) limits.steps (f.steps arg sel) (f.result sel arg)).1

private theorem afterSteps_contract (s : Evaluation) (steps : Usize) (sites : List (Span × Str)) (r : Outcome Value)
    (allowed : Allowed r) (reads : ReadOutcome r) :
    let final := afterSteps s steps sites r
    Allowed final.1 ∧ ReadOutcome final.1 ∧ final.2 = s := by
  induction sites generalizing steps with
  | nil => exact ⟨allowed, reads, rfl⟩
  | cons site tail ih =>
    obtain ⟨span, operation⟩ := site
    cases checked : steps.checked_sub 1#usize with
    | none => simp [afterSteps, checked, rejectedStep, IndexLiteralRun.stepLimit, Allowed, ReadOutcome]
    | some left => simpa only [afterSteps, checked] using ih left

def Checks.context_selected : Prop :=
  ProgramProof.SlotsTake →
  ∀ {p : Program} {input : PreparedInput} {data : PreparedInputData}
    (_lib : IndexOperand.Library) (_pub : PublicationLibrary)
    (_text : PowerDiagnostics.Text) (_calls : IntegerBoundary.Calls)
    (_pop : SelectorScopePop) (_itemsPop : IndexPreparedRun.ReceiverPop)
    (i : Inputs p) (_ready : Prepared p input data) (_empty : EmptyMap p)
    (root : ParsedTree) (f : IndexPreparedRun.Form root) (arg sel : Outcome Value) (_inputs : InputsAt data f arg sel)
    (right : OperandShape) (_rightKind : f.query.kind = right.kind)
    (_receiverFits : IndexPreparedRun.FitsHostSlot f.receiver) (_selectorFits : IndexPreparedRun.FitsHostSlot f.query)
    (_built : LinearProgram.lower root = .ok p.program)
    (ctx : EvaluationContext) (reply : Bool) (_polled : EvaluationContext.is_cancelled ctx = .ok reply),
    let out := Program.evaluate_with_context p (some input) ctx
    ∃ limits, limitsOf p.environment = .ok limits ∧
      match reply with
      | false => SelectionContent f arg sel → ReadOutcome (f.result sel arg) →
        FullReturn (ExecutionReturns p.program f arg sel)
          p.program.origin.span i.source.source_id out (selectedOutcome i data ctx limits f arg sel)
      | true => out = .ok (.Err .Cancelled)

theorem context_selected : Checks.context_selected := by
  intro take p input data lib pub text calls pop itemsPop i ready empty root f arg sel inputs right rightKind
    receiverFits selectorFits built ctx reply polled
  obtain ⟨left, leftKind⟩ := leaf_shape inputs.1
  obtain ⟨limits, configured⟩ := ProgramProof.limits_available p.environment
  refine ⟨limits, configured, ?_⟩
  let s := preparedState i data ctx limits
  have compiled := built
  rw [IndexLowering.lowering_effect lib.shared pop root f.receiver f.selector left right f.kind leftKind rightKind] at compiled
  obtain ⟨usedLeft, leftCopy, remaining⟩ := NumberStorageProof.bind_returned compiled
  obtain ⟨usedRight, rightCopy, assembled⟩ := NumberStorageProof.bind_returned remaining
  have code : p.program = IndexLowering.program root.root f.receiver f.query usedLeft usedRight :=
    (Result.ok_injective assembled).symm
  cases reply with
  | true =>
    obtain ⟨env, bound, same⟩ := ready.same
    have stopped := IndexPreparedRun.cancelled s limits.steps root.root f.receiver f.query usedLeft usedRight polled
    rw [← code] at stopped
    have observed : evaluate.answer.observed Polls.fixed s p.program limits.steps = .ok (.Err (.Runtime .Cancelled), s) := by
      simpa only [evaluate.answer.observed_fixed] using stopped
    rw [← ProgramProof.fixed_program]
    exact (OrderingEvaluation.prepared i ctx limits take configured bound ready.loaded same).2.2.2
      (IndexDelivery.stopped observed)
  | false =>
    dsimp only
    intro content reads
    have run := IndexPreparedRun.selected_program lib text calls pop itemsPop s limits.steps root f right rightKind
      arg sel inputs.1 inputs.2 receiverFits selectorFits polled content
    rw [built] at run
    change Run _ (Std.bind (.ok p.program) (fun p => evaluate.answer s p limits.steps)) _ at run
    rw [Std.bind_ok] at run
    have result := afterSteps_contract s limits.steps (f.steps arg sel) (f.result sel arg)
      (result_allowed f arg sel inputs) reads
    let expected := selectedOutcome i data ctx limits f arg sel
    have state : afterSteps s limits.steps (f.steps arg sel) (f.result sel arg) = (expected, s) :=
      Prod.ext rfl result.2.2
    rw [state] at run
    have observed : Run (ExecutionReturns p.program f arg sel)
        (evaluate.answer.observed Polls.fixed s p.program limits.steps) (· = (expected, s)) := by
      apply OrderingEvaluation.run_returns (by simpa only [evaluate.answer.observed_fixed] using run)
      intro h
      refine ⟨?_, ?_, ?_⟩
      · rw [leftKind]
        exact IndexPreparedRun.loweredOperandReturns left usedLeft leftCopy
      · rw [rightKind]
        exact IndexPreparedRun.loweredOperandReturns right usedRight rightCopy
      · intro q same
        have equal := Result.ok_injective same
        subst q
        exact h
    have origin : p.program.origin.operation.text p.program = .ok (toStr "[") := by rw [code]; rfl
    exact delivered take pub text i empty ctx limits configured ready origin expected
      result.1 result.2.1 observed

def Checks.basic_selected : Prop :=
  ProgramProof.SlotsTake →
  ∀ {p : Program} {input : PreparedInput} {data : PreparedInputData}
    (_lib : IndexOperand.Library) (_pub : PublicationLibrary)
    (_text : PowerDiagnostics.Text) (_calls : IntegerBoundary.Calls)
    (_pop : SelectorScopePop) (_itemsPop : IndexPreparedRun.ReceiverPop)
    (i : Inputs p) (_ready : Prepared p input data) (_empty : EmptyMap p)
    (_unset : Unset) (_view : Viewed (none : Option CancellationSignal)) (_heap : ∃ a, DefaultStorage = .ok a)
    (root : ParsedTree) (f : IndexPreparedRun.Form root) (arg sel : Outcome Value) (_inputs : InputsAt data f arg sel)
    (right : OperandShape) (_rightKind : f.query.kind = right.kind)
    (_receiverFits : IndexPreparedRun.FitsHostSlot f.receiver) (_selectorFits : IndexPreparedRun.FitsHostSlot f.query)
    (_built : LinearProgram.lower root = .ok p.program),
    SelectionContent f arg sel → ReadOutcome (f.result sel arg) →
      ∃ ctx limits, ProgramExtract.evaluation_context.EvaluationContext.new = .ok ctx ∧ limitsOf p.environment = .ok limits ∧
        BothReturns (ExecutionReturns p.program f arg sel) p input i.source.source_id
          (selectedOutcome i data ctx limits f arg sel)

theorem basic_selected : Checks.basic_selected := by
  intro take p input data lib pub text calls pop itemsPop i ready empty unset view heap root f arg sel inputs right
    rightKind receiverFits selectorFits built content reads
  obtain ⟨ctx, made, _, active⟩ := ProgramProof.fresh unset view heap
  obtain ⟨limits, configured, full⟩ :=
    context_selected take lib pub text calls pop itemsPop i ready empty root f arg sel inputs right rightKind
      receiverFits selectorFits built ctx false active
  refine ⟨ctx, limits, made, configured, both ?_⟩
  simpa only [Program.evaluate_prepared, made, Std.bind_ok] using full content reads

def Checks.host_selected : Prop :=
  ProgramProof.SlotsTake →
  ∀ {p : Program} {input : PreparedInput} {data : PreparedInputData}
    (_lib : IndexOperand.Library) (_pub : PublicationLibrary)
    (_text : PowerDiagnostics.Text) (_calls : IntegerBoundary.Calls)
    (_pop : SelectorScopePop) (_itemsPop : IndexPreparedRun.ReceiverPop)
    (i : Inputs p) (_ready : Prepared p input data) (_empty : EmptyMap p)
    (_unset : Unset) (_view : Viewed (none : Option CancellationSignal)) (_heap : ∃ a, DefaultStorage = .ok a)
    (root : ParsedTree) (f : IndexPreparedRun.Form root)
    (right : OperandShape) (_rightKind : f.query.kind = right.kind)
    (k j : Usize) (x y : Key) (a b : Str) (lhs rhs : Option Value)
    (_kind : f.receiver.kind = .Host k x) (_named : readName x = .ok a) (_leftRead : OrderingEvaluation.Reads (some data.slots) k lhs)
    (_whenList : ∀ xs, lhs = some (.List xs) →
      f.query.kind = .Host j y ∧ readName y = .ok b ∧ OrderingEvaluation.Reads (some data.slots) j rhs)
    (_receiverFits : IndexPreparedRun.FitsHostSlot f.receiver) (_selectorFits : IndexPreparedRun.FitsHostSlot f.query)
    (_built : LinearProgram.lower root = .ok p.program),
    let arg := OrderingEvaluation.lookupResult f.receiver.span a lhs
    let sel := OrderingEvaluation.lookupResult f.query.span b rhs
    let out := f.result sel arg
    let returns := ExecutionReturns p.program f arg sel
    SelectionContent f arg sel → ReadOutcome out →
      ∃ ctx limits, ProgramExtract.evaluation_context.EvaluationContext.new = .ok ctx ∧ limitsOf p.environment = .ok limits ∧
        let result := selectedOutcome i data ctx limits f arg sel
        BothReturns returns p input i.source.source_id result ∧ NumericReturn returns p input i.source.source_id result

theorem host_selected : Checks.host_selected := by
  intro take p input data lib pub text calls pop itemsPop i ready empty unset view heap root f right rightKind k j x y
    a b lhs rhs kind named leftRead whenList receiverFits selectorFits built
  dsimp only
  intro content reads
  let arg := OrderingEvaluation.lookupResult f.receiver.span a lhs
  let sel := OrderingEvaluation.lookupResult f.query.span b rhs
  have pair : InputsAt data f arg sel := by
    refine ⟨.host k x a lhs kind named leftRead, ?_⟩
    intro xs found
    have isList : lhs = some (.List xs) := by
      cases lhs with
      | none => contradiction
      | some v => exact congrArg some (core.result.Result.Ok.inj found)
    obtain ⟨query, spelling, read⟩ := whenList xs isList
    exact .host j y b rhs query spelling read
  obtain ⟨ctx, limits, made, configured, full⟩ :=
    basic_selected take lib pub text calls pop itemsPop i ready empty unset view heap root f arg sel pair
      right rightKind receiverFits selectorFits built content reads
  exact ⟨ctx, limits, made, configured, full, numeric full⟩


def Checks.index : Prop :=
  ProgramProof.SlotsTake →
  ∀ {p : Program} {input : PreparedInput} {data : PreparedInputData}
    (_lib : IndexOperand.Library) (_pub : PublicationLibrary) (_text : PowerDiagnostics.Text)
    (_calls : IntegerBoundary.Calls) (_pop : SelectorScopePop)
    (_itemsPop : IndexPreparedRun.ReceiverPop)
    (i : Inputs p) (_ready : Prepared p input data) (_empty : EmptyMap p)
    (_unset : Unset) (_view : Viewed (none : Option CancellationSignal)) (_heap : ∃ a, DefaultStorage = .ok a)
    (root : ParsedTree) (l r : Expr) (slot : Usize) (key : Key) (spelling : Str) (items : Collection Value) (n : Number)
    (_form : IndexShape root l r) (_lhs : l.kind = .Host slot key) (_rhs : r.kind = .Number n)
    (_built : LinearProgram.lower root = .ok p.program) (_fit : slot.val ≤ U32.max)
    (_named : readName key = .ok spelling) (_found : OrderingEvaluation.Reads (some data.slots) slot (some (.List items))),
    let selected := IndexOperand.answer r (toStr "[") (IndexOperand.rows items).val (.Number n)
    (IsNarrow n ∨ WideCopyValue) → (IsNarrow n ∨ WideReads) →
    CopyOutcome selected → ReadOutcome selected →
      ∃ ctx limits, ProgramExtract.evaluation_context.EvaluationContext.new = .ok ctx ∧ limitsOf p.environment = .ok limits ∧
        BothReturns (ExactStack.constantReturns p.program.constants.val 0 ∧ selectedReturns selected)
          p input i.source.source_id
          (selectedOutcome i data ctx limits ⟨l, r, _form⟩ (.Ok (.List items)) (.Ok (.Number n)))

theorem index : Checks.index := by
  intro take p input data lib pub text calls pop itemsPop i ready empty unset view heap
    root l r slot key spelling items n form lhs rhs built fit named found
  dsimp only
  intro copy reads selectedCopy selectedRead
  let f : IndexPreparedRun.Form root := ⟨l, r, form⟩
  have query : f.query.kind = .Number n := form.query_number n rhs
  let arg : Outcome Value := .Ok (.List items)
  let sel : Outcome Value := .Ok (.Number n)
  have inputs : InputsAt data f arg sel :=
    ⟨.host slot key spelling (some (.List items)) lhs named found, fun _ _ => .number n query⟩
  have leftFit : IndexPreparedRun.FitsHostSlot l := by
    intro j k kind
    rw [lhs] at kind
    cases kind
    exact fit
  have rightFit : IndexPreparedRun.FitsHostSlot f.query := by
    intro j k kind
    rw [query] at kind
    cases kind
  have content : SelectionContent f arg sel := by
    refine ⟨trivial, ?_⟩
    intro xs same
    exact ⟨copy, reads, selectedCopy⟩
  obtain ⟨ctx, limits, made, configured, full⟩ :=
    basic_selected take lib pub text calls pop itemsPop i ready empty unset view heap root f
      arg sel inputs (.number n) query leftFit rightFit built content selectedRead
  have equation : ExecutionReturns p.program f arg sel =
      (ExactStack.constantReturns p.program.constants.val 0 ∧ selectedReturns (f.result sel arg)) := by
    unfold ExecutionReturns OperandReturns
    simp only [show f.receiver.kind = .Host slot key from lhs, query, arg, selectedReturns,
      true_and, core.result.Result.Ok.injEq, Value.List.injEq]
    apply propext
    constructor
    · intro h
      exact h items rfl
    · intro h xs same
      exact h
  rw [equation] at full
  exact ⟨ctx, limits, made, configured, full⟩

private theorem literal_outcome (s : Evaluation) (steps : Usize) (root receiver child : Expr)
    (b : Bool) (header width : Usize) :
    let result := IndexLiteralRun.result s steps root receiver child b header width
    (∃ final, result = .ok (.Ok (.Boolean b), final) ∧ final.warnings = s.warnings) ∨
    (∃ d final, result = .ok (.Err (.Failure d), final) ∧ d.code = .Borrowed (toStr "RESOURCE_LIMIT")) := by
  dsimp only
  generalize observed : IndexLiteralRun.result s steps root receiver child b header width = result
  cases hasHeader : s.memory_remaining.checked_sub header with
  | none =>
    simp only [IndexLiteralRun.result, IndexLiteralRun.visit, IndexCollection.listResult, IndexCollection.charge,
      hasHeader] at observed
    repeat' split at observed
    all_goals exact .inr ⟨_, _, observed.symm, rfl⟩
  | some left =>
    cases hasRows : left.checked_sub width <;>
      simp only [IndexLiteralRun.result, IndexLiteralRun.visit, IndexCollection.listResult, IndexCollection.charge,
        hasHeader, hasRows] at observed
    all_goals repeat' split at observed
    all_goals first | exact .inl ⟨_, observed.symm, rfl⟩ | exact .inr ⟨_, _, observed.symm, rfl⟩

theorem literal_singleton (take : ProgramProof.SlotsTake)
    (lib : IndexOperand.Library) (collections : IndexLiteralRun.CollectionLibrary)
    (ints : feelite.Feelite.IntegerProjectionPremises.Contracts) (text : PowerDiagnostics.Text)
    (scopePop : SelectorScopePop) (itemsPop : IndexPreparedRun.ReceiverPop)
    (i : Inputs p) (unset : Unset) (view : Viewed (none : Option CancellationSignal))
    (heap : ∃ a, DefaultStorage = .ok a)
    (root : ParsedTree) (receiver child query : Expr) (b : Bool) (n : Number)
    (form : IndexShape root receiver query)
    (list : receiver.kind = .List (alloc.vec.Vec.from [child] (by simp; scalar_tac)))
    (boolean : child.kind = .Boolean b) (number : query.kind = .Number n)
    (one : RestatementView.value (stored n).1 = 1)
    (lowered : LinearProgram.lower root = .ok p.program)
    (reads : IsNarrow n ∨ WideReads) (copies : IsNarrow n ∨ WideCopyValue) :
    let returns := match n with | .Narrow _ => True | .Wide ptr => CloneReturns ptr
    ∃ ctx limits header width,
      ProgramExtract.evaluation_context.EvaluationContext.new = .ok ctx ∧
      limitsOf p.environment = .ok limits ∧
      LinearIndexExtract.core.mem.size_of (CollectionBacking Value) = .ok header ∧
      LinearIndexExtract.core.mem.size_of Value = .ok width ∧
      let result := IndexLiteralRun.result (start i ctx limits) limits.steps root.root receiver child b header width
      ((∃ final, result = .ok (.Ok (.Boolean b), final)) ∧
        Run returns (Program.evaluate p) (· = .Ok (.Value (.Boolean b))) ∧
        Run returns (Program.evaluate_value p) (· = .Ok (.Boolean b))) ∨
      (∃ raw final, result = .ok (.Err (.Failure raw), final) ∧ raw.code = .Borrowed (toStr "RESOURCE_LIMIT") ∧
        let d := mark i.source.source_id raw
        Run returns (Program.evaluate p) (· = .Err (.Diagnostic d)) ∧
        Run returns (Program.evaluate_value p) (· = .Err (.Runtime (.Diagnostic d)))) := by
  obtain ⟨ctx, made, _, active⟩ := ProgramProof.fresh unset view heap
  obtain ⟨limits, configured⟩ := ProgramProof.limits_available p.environment
  let s := start i ctx limits
  rw [IndexLowering.singletonEffect scopePop root receiver child query b n form list boolean number] at lowered
  obtain ⟨used, copied, lowered⟩ := NumberStorageProof.bind_returned lowered
  have copyResult : IndexLowering.copyShape (.number n) = .ok (.number used) := by
    change Std.bind (LinearIndexExtract.number.Number.Insts.CoreCloneClone.clone n) _ = _
    rw [copied, Std.bind_ok]
  have content : ∀ ptr, (OperandShape.number n).kind = .Number (.Wide ptr) → WideCopyValue := by
    intro ptr kind
    have same := OutcomeCall.«syntax».ast.ExprKind.Number.inj kind
    rw [same] at copies
    exact copies.resolve_left id
  have same := OperandShape.number.inj ((IndexLowering.shapeRun (.number n) content).1 _ copyResult)
  subst used
  have shape : p.program = IndexLowering.singletonProgram root.root receiver child query b n :=
    (Result.ok_injective lowered).symm
  have origin : p.program.origin.operation.text p.program = .ok (toStr "[") := by rw [shape]; rfl
  obtain ⟨header, width, backing, element, ran⟩ := IndexLiteralRun.singleton lib collections ints text itemsPop s
    limits.steps root.root receiver child query b n one copied reads active
  refine ⟨ctx, limits, header, width, made, configured, backing, element, ?_⟩
  have observed : evaluate.answer.observed Polls.fixed s p.program limits.steps =
      IndexLiteralRun.result s limits.steps root.root receiver child b header width := by
    rw [evaluate.answer.observed_fixed, shape]
    exact ran
  have link := ProgramProof.returned (take ProgramProof.emptyWideSlots) Polls.fixed p i ctx limits configured
  rw [ProgramProof.fixed_program] at link
  rcases literal_outcome s limits.steps root.root receiver child b header width with good | bad
  · obtain ⟨final, value, warnings⟩ := good
    rw [value] at observed
    have valid : validate (.Boolean b) p.program.origin.span (toStr "[") = .ok (.Ok ()) := by
      simp only [validate, IndexPublicationExtract.value.Value.numeric_domain, Std.bind_ok]
    have published := (IndexDelivery.accepted origin observed valid).1
    have noWarnings : final.warnings.val = [] := by rw [warnings]; rfl
    have full := link.1 (.Boolean b) (by simpa only [IndexDelivery.success, noWarnings, List.length_nil, ↓reduceIte] using published)
    have evaluated : Program.evaluate p = .ok (.Ok (.Value (.Boolean b))) := by
      simp only [Program.evaluate, made, Std.bind_ok, full]
    exact .inl ⟨⟨final, value⟩, OrderingEvaluation.run_of_eq evaluated,
      OrderingEvaluation.run_of_eq ((ProgramProof.value_only p).1 _ evaluated)⟩
  · obtain ⟨raw, final, failed, code⟩ := bad
    rw [failed] at observed
    have full := link.2.2.1 raw (IndexDelivery.diagnostic observed)
    have evaluated : Program.evaluate p = .ok (.Err (.Diagnostic (mark i.source.source_id raw))) := by
      simp only [Program.evaluate, made, Std.bind_ok, full]
    exact .inr ⟨raw, final, failed, code, OrderingEvaluation.run_of_eq evaluated,
      OrderingEvaluation.run_of_eq ((ProgramProof.value_only p).2.2 _ evaluated)⟩

end
end Feelite.IndexPublic
