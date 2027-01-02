import CProgramEntry
import RootDispatch
import ScalarCallPublic
import DivisionDelivery
import RangeDiagnostic
import ScalarCallBindings
import ScalarRound
import ProgramSource

namespace Feelite.ProgramTranscendental

open Aeneas Aeneas.Std
open BoundarySpec
open ProgramExtract
open program (Program)
open environment (EvaluationLimits)
open ProgramProof
open ProgramExtract.evaluation_context (EvaluationContext CancellationSignal)
open ScalarEvaluation (firstReply oneLimit one_charges one_refusal admitted_debit builtin_one_stopped)
open OutcomeCall.«syntax».names (Builtin ScalarBuiltin TranscendentalBuiltin)
open OutcomeCall.«syntax».ast (Expr)
open LinearScalarExtract.eval.linear (LinearProgram)
open LinearScalarExtract.eval.source_eval (Machine evaluate run_next step)
open LinearScalarExtract.eval.state (StepBudget)
open CallLowering (Library builtinOne builtinSite builtinName lower_builtin_one site unaryArgs vector)
open ScheduledCallInstructions
open PowerBudgetExtract (Polls)
open PowerBudgetExtract.eval.state (Evaluation)
open OperandCall.value (Value)
open ScalarArguments (single)
open ProgramProof (SlotsTake)
open CProgramEntry (ConstantReturns)
open feelite.diagnostic (Diagnostic)
open DivisionSpec (FixedExactDecimal exactValue)
open PowerDiagnostics (Text numeric)
open private public_domain from ExactPublication
open private storageValue from RootDispatch
open DecimalStorage (Fits)
open RestatementView (StoredValue stored IsNarrow SelectsNarrow WideReads WideCopyValue StoreValue CloneReturns Run)

noncomputable section

abbrev Refusal := Diagnostic → Str → Label → Span → Prop

def InvalidArgument : Refusal := fun d op id span => Reports d op id span (toStr "INVALID_ARGUMENT")

def ResultFor (op : Str) (id : Label) (span : Span)
    (bad : Prop) (refused : Refusal) (valid : FixedExactDecimal → Prop)
    (accept : Number → Prop) (reject : Diagnostic → Prop) : Prop :=
  (bad → ∃ d, refused d op id span ∧ reject d) ∧
  (¬ bad → ∃ v, valid v ∧
    (Fits 38 (exactValue v) → ∃ n w, RestatementView.stored n = w ∧ value w = exactValue v ∧
      w.2 = .Ok () ∧ feelite.number.Number.public_domain n = .ok (.Ok ()) ∧ accept n) ∧
    (¬ Fits 38 (exactValue v) → ∃ d, OutsideRange (exactValue v) d op id span ∧ reject d))

def FullAt (op : Str) (p : Program) (i : Inputs p)
    (bad : Prop) (refused : Refusal) (valid : FixedExactDecimal → Prop) (out : Returned) : Prop :=
  ResultFor op i.source.source_id p.program.origin.span bad refused valid
    (fun n => out = .ok (.Ok (.Value (.Number n))))
    (fun d => out = .ok (.Ok (.NullWithError d)))

def Both (op : Str) (p : Program) (i : Inputs p)
    (bad : Prop) (refused : Refusal) (valid : FixedExactDecimal → Prop) : Prop :=
  ResultFor op i.source.source_id p.program.origin.span bad refused valid
    (fun n => Program.evaluate p = .ok (.Ok (.Value (.Number n))) ∧ Program.evaluate_value p = .ok (.Ok (.Number n)))
    (fun d => Program.evaluate p = .ok (.Ok (.NullWithError d)) ∧
      Program.evaluate_value p = .ok (.Err (.Diagnostic d)))

def CallReturns (p : Program) (bad : Prop) (returns : FixedExactDecimal → Prop) : Prop :=
  ConstantReturns p.program.constants.val 0 ∧
  (¬ bad → ∀ v, returns v → Fits 76 (exactValue v) →
    ∀ slots, ProgramExtract.number.WideSlots.Insts.CoreDefaultDefault.default = .ok slots →
      DecimalRootCaller.PublicationReturns slots v)

def CallContent (a : Number) (bad : Prop) (returns : FixedExactDecimal → Prop) : Prop :=
  (IsNarrow a ∨ (WideReads ∧ WideCopyValue)) ∧
  (¬ bad → ∀ v, returns v → Fits 76 (exactValue v) → SelectsNarrow v ∨ (StoreValue ∧ WideReads))

def BothRun (op : Str) (p : Program) (i : Inputs p)
    (bad : Prop) (refused : Refusal) (valid : FixedExactDecimal → Prop) (returns : Prop) : Prop :=
  Run returns (Program.evaluate p) (fun r => FullAt op p i bad refused valid (.ok r)) ∧
  Run returns (Program.evaluate_value p) (fun r =>
    ResultFor op i.source.source_id p.program.origin.span bad refused valid
      (fun n => r = .Ok (.Number n)) (fun d => r = .Err (.Diagnostic d))) ∧
  (∀ r v, Program.evaluate p = .ok r → Program.evaluate_value p = .ok v →
    Both op p i bad refused valid)

theorem invoke (pos : ScalarFrames.Positional) (s : Evaluation) (span : Span)
    (f : TranscendentalBuiltin) (op : Str) (a : Number)
    (reply : Outcome Value) (slots : feelite.number.WideSlots)
    (call : StackExtract.eval.builtin_transcendental.evaluate s.wide_slots
      s.automatic_scale f op span (single (.Number a)) = .ok (reply, slots)) :
    LinearScalarExtract.eval.eval_builtin_values s span (.Regular (.Transcendental f)) op
      ⟨single (.Number a), 4#u8, none⟩ = .ok (reply, { s with wide_slots := slots }) := by
  simpa only [LinearScalarExtract.eval.eval_builtin_values, call, Std.bind_ok,
    Std.uncurry_apply_pair] using
    RootDispatch.dispatch pos s span f op ⟨single (.Number a), 4#u8, none⟩

theorem prepared_scalar_call (s : Evaluation) (span : Span) (f : ScalarBuiltin) (op : Str)
    (xs : Slice Value) (reply : Outcome Value) (out : feelite.number.WideSlots)
    (bound : ∃ projection,
      StackExtract.eval.builtin_binding.IntegerSlots.bind span (.Scalar f) op xs = .ok projection ∧
        match projection with
        | .Err failure => reply = .Err failure ∧ out = s.wide_slots
        | .Ok _ => ScalarExtract.eval.builtin_scalar.evaluate
            s.wide_slots s.automatic_scale f op xs span = .ok (reply, out)) :
    LinearScalarExtract.eval.eval_builtin_values s span (.Regular (.Scalar f)) op
      ⟨xs, 4#u8, none⟩ = .ok (reply, { s with wide_slots := out }) := by
  obtain ⟨projection, bound, result⟩ := bound
  cases projection with
  | Err failure =>
    obtain ⟨rfl, rfl⟩ := result
    simp only [LinearScalarExtract.eval.eval_builtin_values, StackExtract.eval.eval_builtin_values,
      StackExtract.eval.builtin_binding.validate_call, bound, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      bind_tc_ok, core.convert.FromSame.from]
  | Ok fields =>
    simp only [LinearScalarExtract.eval.eval_builtin_values, StackExtract.eval.eval_builtin_values,
      StackExtract.eval.builtin_binding.validate_call, bound, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, result, Std.uncurry_apply_pair]

theorem unary_answer (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : RangeCloned) (asRef : AsRefNone) (lib : Library)
    (p : Program) (root child : Expr) (f : Builtin) (a : Number)
    (compiled : LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program)
    (shape : root.kind = .Builtin f (unaryArgs child)) (lhs : child.kind = .Number a)
    (polls : Polls) (s : Evaluation) (steps : Usize) (b₁ b₂ : StepBudget)
    (guard₁ : StepBudget.spend_step.observed (polls 0#u32) ⟨steps⟩ s.context = .ok (.Ok (), b₁))
    (guard₂ : StepBudget.spend_step.observed (polls 1#u32) b₁ s.context = .ok (.Ok (), b₂)) :
    evaluate.answer.observed polls s p.program steps =
      LinearScalarExtract.eval.eval_builtin_values s root.span f (builtinName f)
        ⟨single (.Number a), 4#u8, none⟩ := by
  let program := builtinOne root child f (.Number a)
  let call := LinearScalarExtract.eval.eval_builtin_values s root.span f (builtinName f)
    ⟨single (.Number a), 4#u8, none⟩
  have model : p.program = program :=
    Result.ok_injective (compiled.symm.trans (lower_builtin_one borrowed cloned lib root child f a shape lhs))
  change _ = call
  cases returned : call with
  | ret pair =>
    rw [← compiled_run compiled (fun p => evaluate.answer.observed polls s p steps)]
    exact ScheduledCallExecution.run_builtin_one borrowed cloned rangeClone asRef lib root child f a
      shape lhs s pair.2 steps b₁ b₂ pair.1 guard₁ guard₂ returned
  | div | vis =>
    have load : At program 0#u32 (.Copy 1#u32 (.Constant 0#u32)) (site child) :=
      ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
    have arg : Index program.constants 0#u32 = .ok (.Number a) := index_vector _ _ rfl rfl
    have copy : LinearScalarExtract.value.Value.Insts.CoreCloneClone.clone (.Number a) =
        .ok (.Number a) := by
      simp only [LinearScalarExtract.value.Value.Insts.CoreCloneClone.clone, CallLowering.copy lib, Std.bind_ok]
    have copyStep := copy_admitted (next := 1#u32) load arg copy (items := [.Null, .Null])
        (bound := by simp; scalar_tac) (offset := 1) rfl (by scalar_tac) guard₁ (by rfl)
    have callAt : At program 1#u32 (.Call 0#u32 1#u32 0#u32) (builtinSite root f) :=
      ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
    have entry : Index program.calls 0#u32 = .ok ⟨.Builtin f, 1#u32, none⟩ := index_vector _ _ rfl rfl
    have callStep := step_builtin (polls := polls) rangeClone asRef s b₁ 0#u32 1#u32 0#u32 1#u32 f
      (builtinName f) oneWindow (single (.Number a)) callAt entry (by rfl)
      (single_window 1#u32 .Null (.Number a))
    rw [guarded_admitted (pc := 2#u32) guard₂ (by rfl)] at callStep
    have kinds : LinearScalarExtract.eval.source_eval.argument_kinds (single (.Number a)) = .ok 4#u8 :=
      ScheduledCallExecution.numeric_kind a
    have callAtSite : (do
        let kinds ← LinearScalarExtract.eval.source_eval.argument_kinds (single (.Number a))
        LinearScalarExtract.eval.eval_builtin_values s (builtinSite root f).span f (builtinName f)
          ⟨single (.Number a), kinds, none⟩) = call := by
      rw [kinds]
      exact bind_tc_ok _ _
    rw [callAtSite] at callStep
    rw [model, evaluate.answer.observed_start, initial_two rfl, initial_budget steps]
    simp only [Std.bind_ok]
    rw [run_next.answer.observed_next]
    simp only [copyStep, List.set, Std.bind_ok, Std.uncurry_apply_pair,
      core.result.Result.Insts.CoreOpsTry.branch]
    rw [run_next.answer.observed_next, callStep]
    first
    | simp only [callOutcome, returned, Std.bind_div]
      done
    | simp only [callOutcome, returned, Std.bind_vis]
      rename_i effect continuation
      cases effect
      congr
      funext impossible
      exact PEmpty.elim impossible

private theorem answer_of_public_return (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (polls : Polls) (limits : EvaluationLimits) (take : ProgramTake) (cost : limitsOf p.environment = .ok limits)
    {r} (returned : Program.evaluate_with_context.observed polls p none ctx = .ok r) :
    ∃ a, evaluate.answer.observed polls (start i ctx limits) p.program limits.steps = .ok a := by
  have borrowed := i.borrowed
  unfold Viewed at borrowed
  simp only [Program.evaluate_with_context.observed, Program.run.observed, initial_evaluator,
    core.option.Option.map, borrowed, Std.bind_ok, Std.bind_assoc] at returned
  obtain ⟨⟨inside, registers, slots⟩, run, _⟩ := NumberStorageProof.bind_returned returned
  have linked := ProgramProof.host take polls p.program none p.environment ctx limits none i.callbacks
    cost rfl i.environment
  change (do
    let (r, registers, _) ← ProgramExtract.eval.evaluate_host_aware.observed polls p.program none
      p.environment ctx (.new _) emptyWideSlots
    .ok (r, registers)) = (do
      let r ← OutcomeCall.eval.evaluate_host_aware_from_state.observed polls (start i ctx limits) p.program limits.steps
      .ok (r, .new _)) at linked
  simp only [run, bind_tc_ok] at linked
  obtain ⟨result, observed, _⟩ := NumberStorageProof.bind_returned linked.symm
  unfold OutcomeCall.eval.evaluate_host_aware_from_state.observed at observed
  obtain ⟨a, answer, _⟩ := NumberStorageProof.bind_returned observed
  exact ⟨a, answer⟩

theorem observed
    (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : RangeCloned) (asRef : AsRefNone) (lib : Library)
    (take : SlotsTake) (pos : ScalarFrames.Positional) (projection : ExactOperators.Projection)
    (text : Text) (digits : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True)
    (p : Program) (i : Inputs p) (root child : Expr) (f : TranscendentalBuiltin) (a : Number) (op : Str)
    (compiled : LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program)
    (shape : root.kind = .Builtin (.Regular (.Transcendental f)) (unaryArgs child))
    (operationName : builtinName (.Regular (.Transcendental f)) = op) (lhs : child.kind = .Number a)
    (bad : Prop) (refused : Refusal) (returns valid : FixedExactDecimal → Prop) (code msg : Str)
    (reported : ∀ d, Reports d op i.source.source_id p.program.origin.span code →
      d.message = msg → refused d op i.source.source_id p.program.origin.span)
    (compute : (IsNarrow a ∨ WideReads) →
      let raw := StackExtract.eval.builtin_transcendental.evaluate emptyWideSlots
        (scaleOf p.environment) f op p.program.origin.span (single (.Number a))
      (bad → raw = .ok (.Err (numeric p.program.origin.span op code msg), emptyWideSlots)) ∧
      (¬ bad → ∃ v, returns v ∧ valid v ∧ Fits 76 (PublicClassificationSpec.valueOf v) ∧
        raw = DecimalRootCaller.publishAs Value.Number emptyWideSlots p.program.origin.span op v))
    (ctx : EvaluationContext) (polls : Polls) (x y : Bool)
    (first : polls 0#u32 ctx = .ok x) (second : x = false → polls 1#u32 ctx = .ok y)
    (limits : EvaluationLimits) (cost : limitsOf p.environment = .ok limits) :
    let out := Program.evaluate_with_context.observed polls p none ctx
    match oneLimit root child (.Regular (.Transcendental f)) limits.steps x y with
    | some d => out = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
    | none =>
      match firstReply x y false with
      | false => CallContent a bad returns →
          Run (CallReturns p bad returns) out (fun r => FullAt op p i bad refused valid (.ok r))
      | true => (x = true → out = .ok (.Err .Cancelled)) ∧
          (x = false → Run (ConstantReturns p.program.constants.val 0) out (· = .Err .Cancelled)) := by
  let fn : Builtin := .Regular (.Transcendental f)
  have model : p.program = builtinOne root child fn (.Number a) :=
    Result.ok_injective (compiled.symm.trans (lower_builtin_one borrowed cloned lib root child fn a shape lhs))
  have span : p.program.origin.span = root.span := by rw [model]; rfl
  have origin : p.program.origin.operation.text p.program = .ok op := by
    rw [model, ← operationName]
    rfl
  let s := start i ctx limits
  have take := ProgramProof.program_take_of_slots take
  let out := Program.evaluate_with_context.observed polls p none ctx
  dsimp only
  cases admission : oneLimit root child (.Regular (.Transcendental f)) limits.steps x y with
  | some d =>
    apply (returned take polls p i ctx limits cost).2.2.1
    apply StackDelivery.diagnostic (next := s)
    rw [model]
    exact ScalarRun.refuse_one lib polls s limits.steps root child fn a _
      (one_refusal text polls s limits.steps root child fn a x y first second admission)
  | none =>
    cases finish : firstReply x y false with
    | true =>
      have stopped : out = .ok (.Err .Cancelled) := by
        apply (returned take polls p i ctx limits cost).2.2.2
        apply StackDelivery.stopped (next := s)
        rw [model]
        exact builtin_one_stopped polls lib root child fn a s limits.steps x y first second admission finish
      exact ⟨fun _ => stopped,
        fun _ => ⟨fun r h => (Result.ok_injective (stopped.symm.trans h)).symm,
          fun _ => ⟨_, stopped⟩⟩⟩
    | false =>
      intro content
      have pollsOff : x = false ∧ y = false := by
        cases x <;> cases y <;> simp_all [firstReply]
      rw [pollsOff.1, pollsOff.2] at admission
      obtain ⟨left, last, paid, paidCall⟩ := one_charges admission
      have guard₁ := admitted_debit (polls 0#u32) s limits.steps left (first.trans (congrArg _ pollsOff.1)) paid
      have guard₂ := admitted_debit (polls 1#u32) s left last ((second pollsOff.1).trans (congrArg _ pollsOff.2)) paidCall
      have compute := compute (content.1.imp_right And.left)
      let raw := StackExtract.eval.builtin_transcendental.evaluate emptyWideSlots
        (scaleOf p.environment) f op p.program.origin.span (single (.Number a))
      let withState := fun (r, slots) => (.ok (r, { s with wide_slots := slots }) :
        Result (Outcome Value × Evaluation))
      have answer : evaluate.answer.observed polls s p.program limits.steps = Std.bind raw withState := by
        have arrived := unary_answer borrowed cloned rangeClone asRef lib p root child fn a compiled shape lhs
          polls s limits.steps ⟨left⟩ ⟨last⟩ guard₁ guard₂
        rw [arrived, ← span, operationName]
        change StackExtract.eval.eval_builtin_values s p.program.origin.span fn op
          ⟨single (.Number a), 4#u8, none⟩ = _
        refine (RootDispatch.dispatch pos s p.program.origin.span f op _).trans ?_
        change Std.bind raw _ = Std.bind raw withState
        apply congrArg (Std.bind raw)
        funext ⟨reply, slots⟩
        rfl
      have liftCall (reply : Outcome Value) (slots : feelite.number.WideSlots)
          (called : raw = .ok (reply, slots)) :
          evaluate.answer.observed polls s p.program limits.steps = .ok (reply, { s with wide_slots := slots }) := by
        rw [answer, called, Std.bind_ok]
      by_cases invalid : bad
      · have called := liftCall _ _ (compute.1 invalid)
        have delivered := ProgramDivision.deliver_numeric text projection p i ctx limits take cost polls
          {s with wide_slots := emptyWideSlots} rfl op origin
          (fun reply => reply = .Err (numeric p.program.origin.span op code msg))
          (fun _ equality => equality.symm ▸ called)
        obtain ⟨d, report, message, published⟩ := delivered.1 rfl
        refine ⟨fun r h => ?_, fun _ => ⟨_, published⟩⟩
        exact ⟨fun _ => ⟨d, reported d report message, h.symm.trans published⟩,
          fun good => (good invalid).elim⟩
      · obtain ⟨v, report, correct, fits, computed⟩ := compute.2 invalid
        have exactOf : PublicClassificationSpec.valueOf v = exactValue v :=
          (storageValue v).trans (RootDispatch.operandValue v).symm
        have fitsExact : Fits 76 (exactValue v) := exactOf ▸ fits
        have choice := content.2 invalid v report fitsExact
        have contracts : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True :=
          DecimalClassificationProved.storageContracts digits
        have contentOf (notNarrow : ¬ SelectsNarrow v) : StoreValue :=
          (choice.resolve_left notNarrow).1
        have storage := RootDispatch.resultOfStorage
          (DecimalRootCaller.storage_run emptyWideSlots p.program.origin.span op v (by change (0 : Nat) < 8; decide)
            ⟨contracts.classification, fun _ => contracts.exponent trivial, contracts.branch, contracts.fromResidual⟩ fits)
          contentOf
        change raw = _ at computed
        rw [← computed] at storage
        have published (reply : Outcome Value) (slots : feelite.number.WideSlots)
            (called : raw = .ok (reply, slots)) :
            FullAt op p i bad refused valid out ∧ ∃ r, out = .ok r := by
          obtain ⟨number, output, _, value, classed⟩ := (storage.1 _ called).2.2
            (choice.imp_right And.left)
          have reads : WideReads ∨ IsNarrow number := by
            rcases choice with narrow | ⟨_, reads⟩
            · obtain ⟨other, rep, copy⟩ := RootDispatch.publishes_narrow contracts emptyWideSlots
                p.program.origin.span op v fits narrow
              rw [computed, copy] at called
              have eq := congrArg Prod.fst (Result.ok_injective called)
              rw [output] at eq
              cases eq
              exact Or.inr rep
            · exact Or.inl reads
          have held : Holds (stored number) (exactValue v) :=
            ⟨value.trans exactOf, classed⟩
          have traced := liftCall reply slots called
          rw [output] at traced
          let next := {s with wide_slots := slots}
          have clean : next.warnings.val = [] := rfl
          have checked := ProgramDivision.deliver_numeric text projection p i ctx limits take cost polls next clean
            op origin (fun r => r = .Ok (.Number number)) (fun _ eq => eq.symm ▸ traced)
          have large := (checked.2 rfl held reads).2
          have pass (fit : Fits 38 (exactValue v)) :
              (stored number).2 = .Ok () ∧ feelite.number.Number.public_domain number = .ok (.Ok ()) ∧
                out = .ok (.Ok (.Value (.Number number))) := by
            have tag := (ExactStack.classifies held).mpr fit
            have validates := (ExactOperators.publish projection text p.program.origin.span op number held reads).1 fit
            have inside := (StackDelivery.accepted origin traced validates).1
            exact ⟨tag, (public_domain number reads).trans (congrArg Result.ok tag),
              (returned take polls p i ctx limits cost).1 _ (by
                have warnings : s.warnings.val = [] := rfl
                simpa only [StackDelivery.success, warnings, List.length_nil, ↓reduceIte] using inside)⟩
          refine ⟨⟨fun contradiction => (invalid contradiction).elim,
            fun _ => ⟨v, correct, ?_, large⟩⟩, ?_⟩
          · intro fit
            obtain ⟨tag, domain, returned⟩ := pass fit
            exact ⟨number, stored number, rfl, held.1, tag, domain, returned⟩
          · by_cases fit : Fits 38 (exactValue v)
            · exact ⟨_, (pass fit).2.2⟩
            · obtain ⟨d, _, rejected⟩ := large fit
              exact ⟨_, rejected⟩
        refine ⟨fun r actual => ?_, fun conditions => ?_⟩
        · obtain ⟨result, evaluated⟩ := answer_of_public_return p i ctx polls limits take cost actual
          rw [answer] at evaluated
          obtain ⟨⟨reply, slots⟩, called, _⟩ := NumberStorageProof.bind_returned evaluated
          change out = .ok r at actual
          simpa only [actual] using (published reply slots called).1
        · obtain ⟨⟨reply, slots⟩, called⟩ := storage.2
            (conditions.2 invalid v report fitsExact emptyWideSlots rfl)
          exact (published reply slots called).2

private theorem bothOf (p : Program) (i : Inputs p) (op : Str)
    (bad : Prop) (refused : Refusal) (valid : FixedExactDecimal → Prop) {r}
    (returned : Program.evaluate p = .ok r)
    (full : FullAt op p i bad refused valid (.ok r)) :
    Both op p i bad refused valid := by
  unfold FullAt ResultFor at full
  unfold Both ResultFor
  have accepted (n : Number) (h : (.ok r : Returned) = .ok (.Ok (.Value (.Number n)))) :
      Program.evaluate p = .ok (.Ok (.Value (.Number n))) ∧
      Program.evaluate_value p = .ok (.Ok (.Number n)) := by
    have call := returned.trans h
    exact ⟨call, (value_only p).1 _ call⟩
  have rejected (d : feelite.diagnostic.Diagnostic)
      (h : (.ok r : Returned) = .ok (.Ok (.NullWithError d))) :
      Program.evaluate p = .ok (.Ok (.NullWithError d)) ∧
      Program.evaluate_value p = .ok (.Err (.Diagnostic d)) := by
    have call := returned.trans h
    exact ⟨call, (value_only p).2.1 _ call⟩
  constructor
  · intro invalid
    obtain ⟨d, diagnostic, run⟩ := full.1 invalid
    exact ⟨d, diagnostic, rejected d run⟩
  · intro ok
    obtain ⟨v, good, fit, overflow⟩ := full.2 ok
    refine ⟨v, good, fun fits => ?_, fun tooBig => ?_⟩
    · obtain ⟨n, w, sw, value, classed, checked, run⟩ := fit fits
      exact ⟨n, w, sw, value, classed, checked, accepted n run⟩
    · obtain ⟨d, diagnostic, run⟩ := overflow tooBig
      exact ⟨d, diagnostic, rejected d run⟩


private theorem basicAdmitted
    (p : Program) (i : Inputs p) (op : Str) (bad : Prop)
    (refused : Refusal) (valid : FixedExactDecimal → Prop) (returns : Prop)
    (evaluate : ∀ (ctx : EvaluationContext), EvaluationContext.is_cancelled ctx = .ok false →
      Run returns (Program.evaluate_with_context p none ctx)
        (fun r => FullAt op p i bad refused valid (.ok r)))
    (unset : Unset) (signal : Viewed (none : Option CancellationSignal))
    (heap : ∃ a, DefaultStorage = .ok a) :
    BothRun op p i bad refused valid returns := by
  obtain ⟨ctx, made, _, checked⟩ := fresh unset signal heap
  have evaluated := evaluate ctx checked
  have run := show Program.evaluate p =
      Program.evaluate_with_context p none ctx by simp only [Program.evaluate, made, Std.bind_ok]
  rw [← run] at evaluated
  refine ⟨evaluated, ⟨?_, ?_⟩, fun r _ returned _ => ?_⟩
  · intro short closed
    have execution := closed
    unfold Program.evaluate_value at execution
    obtain ⟨r, returned, _⟩ := NumberStorageProof.bind_returned execution
    have both := bothOf p i op bad refused valid returned (evaluated.1 r returned)
    unfold Both ResultFor at both
    unfold ResultFor
    constructor
    · intro invalid
      obtain ⟨d, diagnostic, _, projected⟩ := both.1 invalid
      exact ⟨d, diagnostic, Aeneas.Std.Result.ok_injective (closed.symm.trans projected)⟩
    · intro ok
      obtain ⟨v, good, fit, overflow⟩ := both.2 ok
      refine ⟨v, good, fun fits => ?_, fun tooBig => ?_⟩
      · obtain ⟨n, w, sw, value, classed, checked, _, projected⟩ := fit fits
        exact ⟨n, w, sw, value, classed, checked, Aeneas.Std.Result.ok_injective (closed.symm.trans projected)⟩
      · obtain ⟨d, diagnostic, _, projected⟩ := overflow tooBig
        exact ⟨d, diagnostic, Aeneas.Std.Result.ok_injective (closed.symm.trans projected)⟩
  · intro returns
    obtain ⟨r, returned⟩ := evaluated.2 returns
    have both := bothOf p i op bad refused valid returned (evaluated.1 r returned)
    unfold Both ResultFor at both
    classical
    by_cases invalid : bad
    · obtain ⟨_, _, _, projected⟩ := both.1 invalid
      exact ⟨_, projected⟩
    · obtain ⟨v, _, fit, overflow⟩ := both.2 invalid
      by_cases fits : Fits 38 (exactValue v)
      · obtain ⟨_, _, _, _, _, _, _, projected⟩ := fit fits
        exact ⟨_, projected⟩
      · obtain ⟨_, _, _, projected⟩ := overflow fits
        exact ⟨_, projected⟩
  · exact bothOf p i op bad refused valid returned (evaluated.1 r returned)

def BasicLimited (id : Label) (d : Diagnostic) (p : Program) : Prop :=
  Program.evaluate p = .ok (.Err (.Diagnostic (mark id d))) ∧
    Program.evaluate_value p = .ok (.Err (.Runtime (.Diagnostic (mark id d))))

def BasicAfterLimit (id : Label) (p : Program) (limit : Option Diagnostic) (admitted : Prop) : Prop :=
  match limit with
  | some d => BasicLimited id d p
  | none => admitted

theorem basicFromContext
    (p : Program) (i : Inputs p) (op : Str) (bad : Prop)
    (refused : Refusal) (valid : FixedExactDecimal → Prop) (returns : Prop)
    (limit : Option Diagnostic)
    (evaluate : ∀ (ctx : EvaluationContext), EvaluationContext.is_cancelled ctx = .ok false →
      match limit with
      | some d => Program.evaluate_with_context p none ctx = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
      | none => Run returns (Program.evaluate_with_context p none ctx)
          (fun r => FullAt op p i bad refused valid (.ok r)))
    (unset : Unset) (signal : Viewed (none : Option CancellationSignal))
    (heap : ∃ a, DefaultStorage = .ok a) :
    BasicAfterLimit i.source.source_id p limit (BothRun op p i bad refused valid returns) := by
  cases limit with
  | none => exact basicAdmitted p i op bad refused valid returns evaluate unset signal heap
  | some d =>
    obtain ⟨ctx, made, _, active⟩ := fresh unset signal heap
    have full : Program.evaluate p = .ok (.Err (.Diagnostic (mark i.source.source_id d))) := by
      simp only [Program.evaluate, made, Std.bind_ok, evaluate ctx active]
    exact ⟨full, (value_only p).2.2 _ full⟩

theorem contextFromObserved
    (p : Program) (ctx : EvaluationContext) (id : Label)
    (accept : Returned → Prop) (constantReturns : Prop) (limit : Bool → Bool → Option Diagnostic)
    (preCancel : limit true true = none)
    (observe : ∀ (polls : PowerBudgetExtract.Polls) (x y : Bool),
      polls 0#u32 ctx = .ok x → (x = false → polls 1#u32 ctx = .ok y) →
      let out := Program.evaluate_with_context.observed polls p none ctx
      match limit x y with
      | some d => out = .ok (.Err (.Diagnostic (mark id d)))
      | none =>
        match firstReply x y false with
        | false => accept out
        | true =>
            (x = true → out = .ok (.Err .Cancelled)) ∧
            (x = false → Run constantReturns out (· = .Err .Cancelled)))
    (reply : Bool) (checked : EvaluationContext.is_cancelled ctx = .ok reply) :
    match reply with
    | false =>
      match limit false false with
      | some d => Program.evaluate_with_context p none ctx = .ok (.Err (.Diagnostic (mark id d)))
      | none => accept (Program.evaluate_with_context p none ctx)
    | true => Program.evaluate_with_context p none ctx = .ok (.Err .Cancelled) := by
  have run := observe PowerBudgetExtract.Polls.fixed reply reply checked (fun _ => checked)
  rw [fixed_program] at run
  cases reply with
  | false => cases h : limit false false <;> simpa only [h, firstReply, Bool.false_eq_true, ↓reduceIte] using run
  | true =>
    rw [preCancel] at run
    exact run.1 rfl

end
end Feelite.ProgramTranscendental
