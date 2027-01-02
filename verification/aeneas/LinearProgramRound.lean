import CProgramEntry
import RoundComputation
import ScalarPairPublic
import DivisionDelivery
import ProgramInvalid
import ScalarCallBindings
import RoundInput

namespace Feelite.ProgramRound

open ProgramExtract.environment (EvaluationLimits)

open Aeneas Aeneas.Std
open BoundarySpec
open ProgramExtract
open program (Program)
open evaluation_context (CancellationSignal EvaluationContext)
open ProgramProof
open PowerBudgetExtract (Polls)
open PowerBudgetExtract.eval.state (Evaluation)
open CallLowering (Library unaryArgs binaryArgs)
open ScalarEvaluation (firstReply oneLimit twoLimit)
open LinearScalarExtract.eval.linear (LinearProgram)
open ExactOperators (Projection)
open OutcomeCall.«syntax».ast (Expr Arguments)
open OperandCall.value (Value)
open feelite.diagnostic (Diagnostic)
open ScalarFrames (Prepared)
open LinearScalarExtract.eval.source_eval (evaluate step step_refusal)
open ProgramDivision (Published)
open ScalarRound (builtin)

noncomputable section

open RestatementView (stored IsNarrow SelectsNarrow WideReads WideCopyValue WideNewValue StoreReturnsFor Run)

def ResultFor (op : Str) (id : Label) (span : Span) (m : RoundingMode)
    (a : Number) (b : Option Number)
    (accept : Number → Prop) (reject unsupported : Diagnostic → Prop) : Prop :=
  ResultAt m a b
    (∃ d, Reports d op id span (toStr "SUBSET_UNSUPPORTED") ∧ unsupported d)
    (∃ d, Reports d op id span (toStr "INVALID_ARGUMENT") ∧ reject d)
    (∃ d, RangeReport d op id span .Overflow ∧ reject d)
    (fun q => Published op id span q accept reject)

def FullAt (op : Str) (p : Program) (i : Inputs p) (m : RoundingMode)
    (a : Number) (b : Option Number) (out : Returned) : Prop :=
  ResultFor op i.source.source_id p.program.origin.span m a b
    (fun n => out = .ok (.Ok (.Value (.Number n))))
    (fun d => out = .ok (.Ok (.NullWithError d)))
    (fun d => out = .ok (.Ok (.Invalid noWarnings d)))

def Both (op : Str) (p : Program) (i : Inputs p) (m : RoundingMode)
    (a : Number) (b : Option Number) : Prop :=
  ResultFor op i.source.source_id p.program.origin.span m a b
    (fun n => Program.evaluate p = .ok (.Ok (.Value (.Number n))) ∧
      Program.evaluate_value p = .ok (.Ok (.Number n)))
    (fun d => Program.evaluate p = .ok (.Ok (.NullWithError d)) ∧
      Program.evaluate_value p = .ok (.Err (.Diagnostic d)))
    (fun d => Program.evaluate p = .ok (.Ok (.Invalid noWarnings d)) ∧
      Program.evaluate_value p = .ok (.Err (.Diagnostic d)))

theorem publish (text : PowerDiagnostics.Text) (projection : Projection)
    (p : Program) (i : Inputs p) (empty : EmptyMap p) (ctx : EvaluationContext) (polls : Polls)
    (op : Str) (site : p.program.origin.operation.text p.program = .ok op)
    (m : RoundingMode) (a : Number) (b : Option Number)
    (limits : EvaluationLimits) (take : ProgramTake) (cost : limitsOf p.environment = .ok limits)
    (calculated : Calculated m a b p.program.origin.span op
      (Prepared (start i ctx limits).wide_slots (scaleOf p.environment) p.program.origin.span
        (builtin m) op (RoundInput.inputs (.Number a) b)))
    (reads : ∀ x, Prepared (start i ctx limits).wide_slots (scaleOf p.environment) p.program.origin.span
      (builtin m) op (RoundInput.inputs (.Number a) b) (.Ok (.Number x)) →
        RestatementView.WideReads ∨ RestatementView.IsNarrow x)
    (deliver : ∀ result, Prepared (start i ctx limits).wide_slots (scaleOf p.environment)
      p.program.origin.span (builtin m) op (RoundInput.inputs (.Number a) b) result →
      ∃ next, evaluate.answer.observed polls (start i ctx limits) p.program limits.steps =
        .ok (result, { start i ctx limits with wide_slots := next })) :
    FullAt op p i m a b (Program.evaluate_with_context.observed polls p none ctx) := by
  obtain ⟨report, emit⟩ := ScalarEvaluation.deliverNumeric text projection p i ctx limits take cost polls op site _ deliver
  unfold FullAt ResultFor
  unfold Calculated at calculated
  refine calculated.map ?_ (fun bad => ?_) (fun large => ?_) ?_
  · intro unsupported
    obtain ⟨next, evaluated⟩ := deliver _ unsupported
    have run := (StackDelivery.failed evaluated).1
    exact ⟨_, Reports.of_borrowed rfl, returned_invalid take polls p i ctx limits cost empty _ run⟩
  · obtain ⟨d, fields, _, out⟩ := report bad
    exact ⟨d, fields, out⟩
  · obtain ⟨d, fields, message, out⟩ := report large
    exact ⟨d, fields.range message, out⟩
  · rintro q ⟨x, done, held⟩
    exact emit done held (reads x done)

def arguments (l : Expr) : Option (Expr × Number) → Arguments
  | none => unaryArgs l
  | some (r, _) => binaryArgs l r

def literal : Option (Expr × Number) → Prop
  | none => True
  | some (r, b) => r.kind = .Number b

def decision (r : Option (Expr × Number)) (x y z : Bool) :=
  firstReply x y (if r.isSome then z else false)

def stepLimit (e l : Expr) (m : RoundingMode) (r : Option (Expr × Number))
    (steps : Usize) (x y z : Bool) : Option Diagnostic :=
  let f := OutcomeCall.syntax.names.Builtin.Regular (.Scalar (builtin m))
  match r with
  | none => oneLimit e l f steps x y
  | some (r, _) => twoLimit e l r f steps x y z

noncomputable def kernel (span : Span) (op : Str) (m : RoundingMode)
    (a : Number) (b : Option Number) :
      Result (Outcome feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal) := do
  let scale ← (match b with
    | none => .ok (.Ok none)
    | some n => ScalarExtract.eval.numeric.integer_argument span op (.Number n) :
      Result (Outcome (Option I64)))
  match scale with
  | .Err e => .ok (.Err e)
  | .Ok scale =>
    let target ← feelite.eval.builtin_scalar.quantize_target span op b.isSome scale
    match target with
    | .Err e => .ok (.Err e)
    | .Ok t =>
      let input ← feelite.number.Number.exact_operand_ref a
      let d ← feelite.feelite_decnum.quantize.quantize_fixed input t m
      .ok (.Ok d)

def Stores (span : Span) (op : Str) (m : RoundingMode) (a : Number) (b : Option Number) : Prop :=
  ∀ d, kernel span op m a b = .ok (.Ok d) →
    let choice := match d with
      | .Narrow n => feelite.number.decimal_text.stored_narrow_number n
      | .Wide f => feelite.number.decimal_text.stored_number f
    SelectsNarrow (RestatementView.toFixed d) ∨
      ∀ w, choice = .ok (some (.Wide w)) → StoreReturnsFor w

def StoreContent (span : Span) (op : Str) (m : RoundingMode) (a : Number)
    (b : Option Number) : Prop :=
  ∀ d, kernel span op m a b = .ok (.Ok d) →
    ¬ RestatementView.SelectsNarrow (RestatementView.toFixed d) → WideNewValue ∧ WideCopyValue ∧ WideReads

def BothReturning (returns : Prop) (op : Str) (p : Program) (i : Inputs p) (m : RoundingMode)
    (a : Number) (b : Option Number) : Prop :=
  ResultFor op i.source.source_id p.program.origin.span m a b
    (fun n => Run returns (Program.evaluate p) (· = .Ok (.Value (.Number n))) ∧
      Run returns (Program.evaluate_value p) (· = .Ok (.Number n)))
    (fun d => Run returns (Program.evaluate p) (· = .Ok (.NullWithError d)) ∧
      Run returns (Program.evaluate_value p) (· = .Err (.Diagnostic d)))
    (fun d => Run returns (Program.evaluate p) (· = .Ok (.Invalid noWarnings d)) ∧
      Run returns (Program.evaluate_value p) (· = .Err (.Diagnostic d)))

section

open Aeneas Aeneas.Std BoundarySpec DecimalStorage ProgramProof
open RestatementView (stored WideReads IsNarrow SelectsNarrow toFixed)
open feelite.feelite_decnum (DecimalScale)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimal)
open PowerDiagnostics (overflow)
open ScalarRound (readScale scaleError applyRound)
open private exponent from ScalarRound
open private required required_rounds kernel_rounds from DecimalQuantize

private theorem kernelApplied (span : Span) (op : Str) (m : RoundingMode) (a : Number) (b : Option Number)
    (scale : Option I64) (target : I64) (d : ExactDecimal)
    (read : readScale span op (b.map some) = .ok (.Ok scale))
    (selected : feelite.eval.builtin_scalar.quantize_target span op b.isSome scale = .ok (.Ok target))
    (computed : ScalarRound.roundKernel m a target = .ok d) :
    kernel span op m a b = .ok (.Ok d) := by
  cases b
  case' none =>
    have eq : (.Ok none : Outcome (Option I64)) = .Ok scale := Result.ok_injective read
    obtain rfl := core.result.Result.Ok.inj eq
    simp only [kernel, Std.bind_ok, selected]
  case' some n =>
    change ScalarExtract.eval.numeric.integer_argument span op (.Number n) = .ok (.Ok scale) at read
    simp only [kernel, read, Std.bind_ok, selected]
  all_goals
    have mapped := congrArg (fun result : Result ExactDecimal =>
      Std.bind result (fun rounded => .ok (core.result.Result.Ok rounded : Outcome ExactDecimal))) computed
    simpa only [ScalarRound.roundKernel, bind_tc_eq, Std.bind_assoc, Std.bind_ok] using mapped

private theorem calculatedFromEmpty (lib : Arithmetic)
    (storage : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True)
    (option : NumberStorageSpec.StoreExactPremises)
    (span : Span) (op : Str) (m : RoundingMode) (s : DecimalScale) (a : Number) (b : Option Number)
    (arity : Arity m b.isSome) (reads : IsNarrow a ∨ WideReads)
    (scaleReads : ∀ n, b = some n → IsNarrow n ∨ WideReads)
    (content : StoreContent span op m a b) :
    let eval := ScalarExtract.eval.builtin_scalar.evaluate emptyWideSlots s (builtin m) op
      (RoundInput.inputs (.Number a) b) span
    ResultAt m a b
      (eval = .ok (.Err (.SubsetStop (RoundInput.diagnostic span op)), emptyWideSlots))
      (eval = .ok (.Err (scaleError span op), emptyWideSlots))
      (eval = .ok (.Err (overflow span op), emptyWideSlots))
      (fun q => ∃ n, Holds (stored n) q ∧ (WideReads ∨ IsNarrow n) ∧
        Run (Stores span op m a b) eval (fun (v, _) => v = .Ok (.Number n))) := by
  obtain ⟨result, projected, read⟩ := RoundInput.project lib.text lib.integers span op b scaleReads
  have pass := admitted lib.binding span op m (some a) (b.map some)
    (by cases b <;> exact arity)
  have same : ScalarRound.inputs (some a) (b.map some) = RoundInput.inputs (.Number a) b := by
    cases b <;> rfl
  cases result with
  | Err err =>
    obtain ⟨fraction, rfl⟩ := projected
    have refused : ScalarExtract.eval.builtin_scalar.evaluate emptyWideSlots s (builtin m) op
        (RoundInput.inputs (.Number a) b) span =
          .ok (.Err (.SubsetStop (RoundInput.diagnostic span op)), emptyWideSlots) := by
      cases b with
      | none => exact (fraction ⟨0, by simp [RoundInput.amount]⟩).elim
      | some b => exact ScalarRound.refused emptyWideSlots m s op a b span _ pass read
    refine ⟨fun _ => refused, fun h => (fraction h).elim, ?_⟩
    intro e target
    exact (fraction ⟨-e, target.1⟩).elim
  | Ok scale =>
    obtain ⟨integer, target⟩ := projected
    have round := ScalarRound.rounded lib.text lib.scale lib.quantize storage
      emptyWideSlots m s op a b span scale pass read
    rw [same] at round
    refine ⟨fun h => (h integer).elim, fun _ out => round.2 (fun ⟨e, he⟩ => out ⟨e, (target e).mp he⟩), ?_⟩
    intro e legal
    have targetAt := (target e).mpr legal
    obtain ⟨k, selected, eq, _, _⟩ := exponent lib.scale span op b.isSome scale e targetAt
    obtain ⟨d, computed, valueEq, storedCall⟩ := kernel_rounds lib.quantize emptyWideSlots span op m a k reads
    have valueRound := required_rounds a k m
    rw [eq] at valueRound
    refine ⟨required a k m, valueRound, ?_, ?_⟩
    · intro fit
      have onKernel := kernelApplied span op m a b scale k d read selected computed
      have dFit : Fits 76 (RestatementView.value (toFixed d)) := by
        rw [BoundaryFinalStatementTypes.storage_value_eq, valueEq]
        exact fit
      obtain ⟨n, held, narrowed, storedResult⟩ :=
        ScalarEvaluation.storeExactFromEmpty option storage span op d dFit (fun h => (content d onKernel h).1)
      refine ⟨n, valueEq ▸ held, ?_, ?_⟩
      · by_cases narrow : SelectsNarrow (toFixed d)
        · exact Or.inr (narrowed narrow)
        · exact Or.inl (content d onKernel narrow).2.2
      · have call := ScalarRound.dispatch emptyWideSlots m s op (some a) (b.map some) span
        dsimp only at call
        rw [pass, Std.bind_ok, read, Std.bind_ok, same] at call
        have call' : ScalarExtract.eval.builtin_scalar.evaluate emptyWideSlots s (builtin m) op
            (RoundInput.inputs (.Number a) b) span = applyRound emptyWideSlots m span op a b.isSome scale := by
          cases b <;> exact call
        rw [call', applyRound, selected, Std.bind_ok]
        dsimp only
        rw [storedCall]
        exact ⟨storedResult.1, fun returns => storedResult.2 (returns d onKernel)⟩
    · intro beyond
      have library : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts
          (Fits 76 (RestatementView.value (toFixed d))) :=
        ⟨storage.classification.contracts, fun _ => storage.exponent trivial, storage.branch, storage.fromResidual⟩
      have call := ScalarRound.dispatch emptyWideSlots m s op (some a) (b.map some) span
      dsimp only at call
      rw [pass, Std.bind_ok, read, Std.bind_ok, same] at call
      have call' : ScalarExtract.eval.builtin_scalar.evaluate emptyWideSlots s (builtin m) op
          (RoundInput.inputs (.Number a) b) span = applyRound emptyWideSlots m span op a b.isSome scale := by
        cases b <;> exact call
      rw [call', applyRound, selected, Std.bind_ok]
      dsimp only
      rw [storedCall,
        (BoundaryCommon.store_exact option emptyWideSlots span op d library).2 (by
          rw [BoundaryFinalStatementTypes.storage_value_eq, valueEq]; exact beyond)]
      simp only [PowerDiagnostics.range_error lib.text,
        OperatorOperands.wrap, Std.bind_ok, Std.uncurry_apply_pair]

end

private theorem completed (take : ProgramTake)
    (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone)
    (lib : Arithmetic) (lowering : Library) (pos : ScalarFrames.Positional) (projection : Projection)
    (p : Program) (i : Inputs p) (empty : EmptyMap p) (ctx : EvaluationContext)
    (m : RoundingMode) (op : Str) (e l : Expr) (a : Number) (r : Option (Expr × Number))
    (polls : Polls) (x y z : Bool)
    (compiled : LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program)
    (shape : e.kind = .Builtin (.Regular (.Scalar (builtin m))) (arguments l r))
    (word : CallLowering.builtinName (.Regular (.Scalar (builtin m))) = op)
    (lhs : l.kind = .Number a) (rhs : literal r) (arity : Arity m r.isSome)
    (c₁ : polls 0#u32 ctx = .ok x) (c₂ : x = false → polls 1#u32 ctx = .ok y)
    (c₃ : x = false → y = false → r.isSome = true → polls 2#u32 ctx = .ok z)
    (limits : EvaluationLimits) (cost : limitsOf p.environment = .ok limits)
    (admission : stepLimit e l m r limits.steps x y z = none)
    (running : decision r x y z = false)
    (reads : WideReads ∨ IsNarrow a ∧ (∀ pair ∈ r, IsNarrow pair.2))
    (storage : Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True)
    (option : BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse)
    (content : StoreContent p.program.origin.span op m a (r.map Prod.snd)) :
    let out := Program.evaluate_with_context.observed polls p none ctx
    ResultFor op i.source.source_id p.program.origin.span m a (r.map Prod.snd)
      (fun n => Run (Stores p.program.origin.span op m a (r.map Prod.snd)) out (· = .Ok (.Value (.Number n))))
      (fun d => Run (Stores p.program.origin.span op m a (r.map Prod.snd)) out (· = .Ok (.NullWithError d)))
      (fun d => Run (Stores p.program.origin.span op m a (r.map Prod.snd)) out (· = .Ok (.Invalid noWarnings d))) := by
  let out := Program.evaluate_with_context.observed polls p none ctx
  let xs := RoundInput.inputs (.Number a) (r.map Prod.snd)
  let raw := ScalarExtract.eval.builtin_scalar.evaluate emptyWideSlots (scaleOf p.environment) (builtin m)
    op xs p.program.origin.span
  let fn := builtin m
  have dispatched : p.program.origin.operation.text p.program = .ok op ∧
      ∀ result next, raw = .ok (result, next) →
        ∃ final, evaluate.answer.observed polls (start i ctx limits) p.program limits.steps =
          .ok (result, { start i ctx limits with wide_slots := final }) := by
    have deliver : p.program.origin.span = e.span ∧ p.program.origin.operation.text p.program = .ok op ∧
        ∀ result, Prepared (start i ctx limits).wide_slots (scaleOf p.environment) e.span fn op xs result →
          ∃ next, evaluate.answer.observed polls (start i ctx limits) p.program limits.steps =
            .ok (result, { start i ctx limits with wide_slots := next }) := by
      cases r with
      | none =>
        have h := ScalarEvaluation.deliverOne take borrowed cloned rangeClone asRef lowering p i ctx fn e l a
          polls x y compiled shape lhs c₁ c₂ limits cost lib.text
        change firstReply x y false = false at running
        change oneLimit e l (.Regular (.Scalar fn)) limits.steps x y = none at admission
        dsimp only at h
        rw [admission, running, word] at h
        exact h
      | some lr =>
        obtain ⟨r, b⟩ := lr
        have h := ScalarEvaluation.deliverPair take borrowed cloned rangeClone asRef lowering p i ctx fn e l r
          op a b polls x y z compiled shape word lhs rhs c₁ c₂ (fun h k => c₃ h k rfl) limits cost lib.text
        change firstReply x y z = false at running
        change twoLimit e l r (.Regular (.Scalar fn)) limits.steps x y z = none at admission
        rw [admission, running] at h
        exact h
    obtain ⟨span, origin, deliver⟩ := deliver
    refine ⟨origin, fun result next call => ?_⟩
    rw [← span] at deliver
    exact deliver result ⟨_, ScalarFrames.slots pos p.program.origin.span fn op xs, next, call⟩
  obtain ⟨origin, ready⟩ := dispatched
  have reflect : ∀ answer, out = .ok answer → ∃ result, raw = .ok result := by
    intro answer returned
    cases r with
    | none =>
      exact ScalarEvaluation.scalarOneReturned take borrowed cloned rangeClone asRef lowering pos
        p i ctx fn e l op a polls x y compiled shape word lhs c₁ c₂ limits cost admission running answer returned
    | some lr =>
      obtain ⟨r, b⟩ := lr
      exact ScalarEvaluation.scalarPairReturned take borrowed cloned rangeClone asRef lowering pos
        p i ctx fn e l r op a b polls x y z compiled shape word lhs rhs c₁ c₂
        (fun h k => c₃ h k rfl) limits cost admission running answer returned
  have readsA : IsNarrow a ∨ WideReads :=
    reads.elim Or.inr (fun narrow => Or.inl narrow.1)
  have readsB : ∀ b, r.map Prod.snd = some b → IsNarrow b ∨ WideReads := by
    intro b selected
    rcases reads with wide | narrow
    · exact Or.inr wide
    · cases r with
      | none => cases selected
      | some lr =>
        cases Option.some.inj selected
        exact Or.inl (narrow.2 lr (by simp))
  have calculated := calculatedFromEmpty lib storage option p.program.origin.span op m
    (scaleOf p.environment) a (r.map Prod.snd) (by cases r <;> exact arity) readsA readsB content
  have returnedRun {result} (returned : out = .ok result) :
      Run (Stores p.program.origin.span op m a (r.map Prod.snd)) out (· = result) :=
    ⟨fun _ actual => Result.ok_injective (actual.symm.trans returned), fun _ => ⟨result, returned⟩⟩
  have report {code msg : Str}
      (h : raw = .ok (.Err (PowerDiagnostics.numeric p.program.origin.span op code msg), emptyWideSlots)) :
      ∃ d, Reports d op i.source.source_id p.program.origin.span code ∧ d.message = msg ∧
        Run (Stores p.program.origin.span op m a (r.map Prod.snd)) out (· = .Ok (.NullWithError d)) := by
    let failure := PowerDiagnostics.numeric p.program.origin.span op code msg
    obtain ⟨d, fields, message, returned⟩ := (ScalarEvaluation.deliverNumeric lib.text projection p i ctx limits take cost polls
      op origin (· = .Err failure) (fun v eq => ready v emptyWideSlots (eq.symm ▸ h))).1 rfl
    exact ⟨d, fields, message, returnedRun returned⟩
  unfold ResultFor
  refine calculated.map ?_ (fun h => ?_) (fun h => ?_) ?_
  · intro refused
    obtain ⟨next, evaluated⟩ := ready _ emptyWideSlots refused
    have run := (StackDelivery.failed evaluated).1
    have returned := returned_invalid take polls p i ctx limits cost empty _ run
    exact ⟨_, Reports.of_borrowed rfl, returnedRun returned⟩
  · obtain ⟨d, fields, _, failed⟩ := report h
    exact ⟨d, fields, failed⟩
  · obtain ⟨d, fields, reason, failed⟩ := report h
    exact ⟨d, fields.range reason, failed⟩
  · rintro q ⟨number, held, readsNumber, storedResult⟩
    have outcome := ScalarEvaluation.publishKnownNumber lib.text projection p i ctx limits take cost polls op origin
      number held readsNumber
    have send {response} (finish : (∃ final, evaluate.answer.observed polls (start i ctx limits) p.program limits.steps =
        .ok (.Ok (.Number number), { start i ctx limits with wide_slots := final })) → out = .ok response) :
        Run (Stores p.program.origin.span op m a (r.map Prod.snd)) out (· = response) := by
      apply ScalarEvaluation.runThroughPublication storedResult reflect
      rintro ⟨v, next⟩ called eq
      cases eq
      exact ⟨response, finish (ready _ next called), rfl⟩
    constructor
    · intro small
      obtain ⟨classified, publish⟩ := outcome.1 small
      exact ⟨number, held, classified, send publish⟩
    · intro big
      obtain ⟨diagnostic, fields, publish⟩ := outcome.2 big
      exact ⟨diagnostic, fields, send publish⟩

def Checks.observedFromWords : Prop :=
  ProgramProof.SlotsTake →
  Calls → Library → ScalarFrames.Positional → Projection →
  ∀ (p : Program) (i : Inputs p), EmptyMap p →
  ∀ (ctx : EvaluationContext) (m : RoundingMode) (op : Str)
    (e l : Expr) (a : Number) (r : Option (Expr × Number)) (polls : Polls) (x y z : Bool),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (.Regular (.Scalar (builtin m))) (arguments l r) →
    CallLowering.builtinName (.Regular (.Scalar (builtin m))) = op → l.kind = .Number a → literal r → Arity m r.isSome →
    polls 0#u32 ctx = .ok x → (x = false → polls 1#u32 ctx = .ok y) →
    (x = false → y = false → r.isSome = true → polls 2#u32 ctx = .ok z) →
    ∀ limits, limitsOf p.environment = .ok limits →
    let out := Program.evaluate_with_context.observed polls p none ctx
    match stepLimit e l m r limits.steps x y z with
    | some d => out = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
    | none =>
      if x then out = .ok (.Err .Cancelled)
      else if y then Run (ConstantReturns p 0) out (· = .Err .Cancelled)
      else if r.isSome && z then Run (ConstantReturns p 0 ∧ ConstantReturns p 1) out (· = .Err .Cancelled)
      else (WideReads ∨ IsNarrow a ∧ (∀ pair ∈ r, IsNarrow pair.2)) → (¬ (IsNarrow a ∧ (∀ pair ∈ r, IsNarrow pair.2)) → WideCopyValue) →
        Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
        BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
        StoreContent p.program.origin.span op m a (r.map Prod.snd) →
        Run (ConstantReturns p 0 ∧ (r.isSome → ConstantReturns p 1) ∧
          Stores p.program.origin.span op m a (r.map Prod.snd)) out (fun result => FullAt op p i m a (r.map Prod.snd) (.ok result))

def Checks.observed : Prop :=
  ProgramProof.SlotsTake →
  Arithmetic → Library → ScalarFrames.Positional → Projection →
  ∀ (p : Program) (i : Inputs p), EmptyMap p →
  ∀ (ctx : EvaluationContext) (m : RoundingMode) (op : Str)
    (e l : Expr) (a : Number) (r : Option (Expr × Number)) (polls : Polls) (x y z : Bool),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (.Regular (.Scalar (builtin m))) (arguments l r) →
    CallLowering.builtinName (.Regular (.Scalar (builtin m))) = op → l.kind = .Number a → literal r → Arity m r.isSome →
    polls 0#u32 ctx = .ok x → (x = false → polls 1#u32 ctx = .ok y) →
    (x = false → y = false → r.isSome = true → polls 2#u32 ctx = .ok z) →
    ∀ limits, limitsOf p.environment = .ok limits →
    let out := Program.evaluate_with_context.observed polls p none ctx
    match stepLimit e l m r limits.steps x y z with
    | some d => out = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
    | none =>
      if x then out = .ok (.Err .Cancelled)
      else if y then Run (ConstantReturns p 0) out (· = .Err .Cancelled)
      else if r.isSome && z then Run (ConstantReturns p 0 ∧ ConstantReturns p 1) out (· = .Err .Cancelled)
      else (WideReads ∨ IsNarrow a ∧ (∀ pair ∈ r, IsNarrow pair.2)) → (¬ (IsNarrow a ∧ (∀ pair ∈ r, IsNarrow pair.2)) → WideCopyValue) →
        Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
        BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
        StoreContent p.program.origin.span op m a (r.map Prod.snd) →
        Run (ConstantReturns p 0 ∧ (r.isSome → ConstantReturns p 1) ∧
          Stores p.program.origin.span op m a (r.map Prod.snd)) out (fun result => FullAt op p i m a (r.map Prod.snd) (.ok result))

theorem observed (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) :
    Checks.observed := by
  intro take arithmetic lib pos projection p i empty ctx m op e l a r polls x y z
    compiled shape word lhs rhs arity c₁ c₂ c₃ limits cost
  have take' : ProgramTake := ProgramProof.program_take_of_slots take
  have interrupted :
      match stepLimit e l m r limits.steps x y z with
      | some d => Program.evaluate_with_context.observed polls p none ctx = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
      | none => decision r x y z = true →
        Program.evaluate_with_context.observed polls p none ctx = .ok (.Err .Cancelled) := by
    cases r with
    | none =>
      have run := ScalarEvaluation.deliverOne take' borrowed cloned rangeClone asRef lib p i ctx (builtin m)
        e l a polls x y compiled shape lhs c₁ c₂ limits cost arithmetic.text
      cases failure : oneLimit e l (.Regular (.Scalar (builtin m))) limits.steps x y with
      | some _ => simpa only [stepLimit, failure] using run
      | none =>
        simp only [stepLimit, failure]
        intro stopped
        change firstReply x y false = true at stopped
        simpa only [failure, stopped] using run
    | some lr =>
      obtain ⟨r, b⟩ := lr
      have run := ScalarEvaluation.deliverPair take' borrowed cloned rangeClone asRef lib p i ctx (builtin m)
        e l r op a b polls x y z compiled shape word lhs rhs c₁ c₂ (fun h k => c₃ h k rfl) limits cost arithmetic.text
      cases failure : twoLimit e l r (.Regular (.Scalar (builtin m))) limits.steps x y z with
      | some _ => simpa only [stepLimit, failure] using run
      | none =>
        simp only [stepLimit, failure]
        intro stopped
        change firstReply x y z = true at stopped
        simpa only [failure, stopped] using run
  cases admission : stepLimit e l m r limits.steps x y z with
  | some d => simpa only [admission] using interrupted
  | none =>
    have cancelled (stopped : decision r x y z = true) :
        Program.evaluate_with_context.observed polls p none ctx = .ok (.Err .Cancelled) := by
      rw [admission] at interrupted
      exact interrupted stopped
    cases x
    case true => exact cancelled rfl
    case false =>
      cases y
      case true =>
        have run := cancelled rfl
        exact ⟨fun _ got => Result.ok_injective (got.symm.trans run), fun _ => ⟨_, run⟩⟩
      case false =>
        cases stop : r.isSome && z
        case true =>
          have stopped : decision r false false z = true := by cases r <;> simp_all [decision, firstReply]
          have run := cancelled stopped
          have revealed : Run (ConstantReturns p 0 ∧ ConstantReturns p 1)
              (Program.evaluate_with_context.observed polls p none ctx) (· = .Err .Cancelled) :=
            ⟨fun _ got => Result.ok_injective (got.symm.trans run), fun _ => ⟨_, run⟩⟩
          simpa only [Bool.false_eq_true, ↓reduceIte, stop] using revealed
        case false =>
          have running : decision r false false z = false := by cases r <;> simp_all [decision, firstReply]
          dsimp only
          simp only [Bool.false_eq_true, ↓reduceIte]
          intro reads _ storage option content
          have result := completed take' borrowed cloned rangeClone asRef arithmetic lib pos projection
            p i empty ctx m op e l a r polls false false z compiled shape word lhs rhs arity c₁ c₂ c₃
            limits cost admission running reads storage option content
          refine ⟨?_, ?_⟩
          · intro result' h
            unfold FullAt ResultFor
            exact ResultAt.map result
              (fun ⟨d, fields, v⟩ => ⟨d, fields, congrArg Result.ok (v.1 result' h)⟩)
              (fun ⟨d, fields, v⟩ => ⟨d, fields, congrArg Result.ok (v.1 result' h)⟩)
              (fun ⟨d, fields, v⟩ => ⟨d, fields, congrArg Result.ok (v.1 result' h)⟩)
              (fun q pub =>
                ⟨fun fit => by
                  obtain ⟨n, held, classified, v⟩ := pub.1 fit
                  exact ⟨n, held, classified, congrArg Result.ok (v.1 result' h)⟩,
                  fun big => by
                    obtain ⟨d, fields, v⟩ := pub.2 big
                    exact ⟨d, fields, congrArg Result.ok (v.1 result' h)⟩⟩)
          · intro returns
            have stores := returns.2.2
            by_cases integer : RoundInput.Integer (RoundInput.amount (r.map Prod.snd))
            · by_cases supported : ∃ e, RoundInput.Position (RoundInput.amount (r.map Prod.snd)) e
              · obtain ⟨e, target⟩ := supported
                obtain ⟨q, _, inside, outside⟩ := result.2.2 e target
                by_cases fit : DecimalStorage.Fits 76 q
                · by_cases small : DecimalStorage.Fits 38 q
                  · obtain ⟨_, _, _, accepted⟩ := (inside fit).1 small
                    exact accepted.2 stores
                  · obtain ⟨_, _, rejected⟩ := (inside fit).2 small
                    exact rejected.2 stores
                · obtain ⟨_, _, rejected⟩ := outside fit
                  exact rejected.2 stores
              · obtain ⟨_, _, rejected⟩ := result.2.1 integer supported
                exact rejected.2 stores
            · obtain ⟨_, _, rejected⟩ := result.1 integer
              exact rejected.2 stores

theorem observedFromWords (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) :
    Checks.observedFromWords := by
  intro take calls
  exact observed borrowed cloned rangeClone asRef take calls.arithmetic

def Checks.contextFromWords : Prop :=
  ProgramProof.SlotsTake →
  Calls → Library → ScalarFrames.Positional → Projection →
  ∀ (p : Program) (i : Inputs p), EmptyMap p →
  ∀ (ctx : EvaluationContext) (m : RoundingMode) (op : Str)
    (e l : Expr) (a : Number) (r : Option (Expr × Number)) (reply : Bool),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (.Regular (.Scalar (builtin m))) (arguments l r) →
    CallLowering.builtinName (.Regular (.Scalar (builtin m))) = op → l.kind = .Number a → literal r → Arity m r.isSome →
    EvaluationContext.is_cancelled ctx = .ok reply →
    ∀ limits, limitsOf p.environment = .ok limits →
    let out := Program.evaluate_with_context p none ctx
    match stepLimit e l m r limits.steps reply reply reply with
    | some d => out = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
    | none =>
      if reply then out = .ok (.Err .Cancelled)
      else (WideReads ∨ IsNarrow a ∧ (∀ pair ∈ r, IsNarrow pair.2)) → (¬ (IsNarrow a ∧ (∀ pair ∈ r, IsNarrow pair.2)) → WideCopyValue) →
        Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
        BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
        StoreContent p.program.origin.span op m a (r.map Prod.snd) →
        Run (ConstantReturns p 0 ∧ (r.isSome → ConstantReturns p 1) ∧
          Stores p.program.origin.span op m a (r.map Prod.snd)) out (fun result => FullAt op p i m a (r.map Prod.snd) (.ok result))

def Checks.context : Prop :=
  ProgramProof.SlotsTake →
  Arithmetic → Library → ScalarFrames.Positional → Projection →
  ∀ (p : Program) (i : Inputs p), EmptyMap p →
  ∀ (ctx : EvaluationContext) (m : RoundingMode) (op : Str)
    (e l : Expr) (a : Number) (r : Option (Expr × Number)) (reply : Bool),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (.Regular (.Scalar (builtin m))) (arguments l r) →
    CallLowering.builtinName (.Regular (.Scalar (builtin m))) = op → l.kind = .Number a → literal r → Arity m r.isSome →
    EvaluationContext.is_cancelled ctx = .ok reply →
    ∀ limits, limitsOf p.environment = .ok limits →
    let out := Program.evaluate_with_context p none ctx
    match stepLimit e l m r limits.steps reply reply reply with
    | some d => out = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
    | none =>
      if reply then out = .ok (.Err .Cancelled)
      else (WideReads ∨ IsNarrow a ∧ (∀ pair ∈ r, IsNarrow pair.2)) → (¬ (IsNarrow a ∧ (∀ pair ∈ r, IsNarrow pair.2)) → WideCopyValue) →
        Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
        BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
        StoreContent p.program.origin.span op m a (r.map Prod.snd) →
        Run (ConstantReturns p 0 ∧ (r.isSome → ConstantReturns p 1) ∧
          Stores p.program.origin.span op m a (r.map Prod.snd)) out (fun result => FullAt op p i m a (r.map Prod.snd) (.ok result))

private theorem contextFromObservation (observed : Checks.observed) :
    Checks.context := by
  intro take calls lib pos projection p i empty ctx m op e l a r reply
    compiled shape word lhs rhs arity poll limits cost
  have run := observed take calls lib pos projection p i empty ctx m op e l a r Polls.fixed
    reply reply reply compiled shape word lhs rhs arity poll (fun _ => poll) (fun _ _ _ => poll) limits cost
  cases reply <;> simpa only [fixed_program, Bool.and_false, Bool.false_eq_true, ↓reduceIte] using run

theorem context (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) :
    Checks.context := by
  exact contextFromObservation (observed borrowed cloned rangeClone asRef)

theorem contextFromWords (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) :
    Checks.contextFromWords := by
  intro take calls
  exact context borrowed cloned rangeClone asRef take calls.arithmetic

def Checks.basicFromWords : Prop :=
  ProgramProof.SlotsTake →
  Calls → Library → ScalarFrames.Positional → Projection →
  Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (i : Inputs p), EmptyMap p →
  ∀ (m : RoundingMode) (op : Str)
    (e l : Expr) (a : Number) (r : Option (Expr × Number)),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (.Regular (.Scalar (builtin m))) (arguments l r) →
    CallLowering.builtinName (.Regular (.Scalar (builtin m))) = op → l.kind = .Number a → literal r → Arity m r.isSome →
    ∀ limits, limitsOf p.environment = .ok limits →
    match stepLimit e l m r limits.steps false false false with
    | some d =>
      Program.evaluate p = .ok (.Err (.Diagnostic (mark i.source.source_id d))) ∧
        Program.evaluate_value p = .ok (.Err (.Runtime (.Diagnostic (mark i.source.source_id d))))
    | none =>
      (WideReads ∨ IsNarrow a ∧ (∀ pair ∈ r, IsNarrow pair.2)) → (¬ (IsNarrow a ∧ (∀ pair ∈ r, IsNarrow pair.2)) → WideCopyValue) →
      Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
      BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
      StoreContent p.program.origin.span op m a (r.map Prod.snd) →
        BothReturning (ConstantReturns p 0 ∧ (r.isSome → ConstantReturns p 1) ∧
          Stores p.program.origin.span op m a (r.map Prod.snd)) op p i m a (r.map Prod.snd)

def Checks.basic : Prop :=
  ProgramProof.SlotsTake →
  Arithmetic → Library → ScalarFrames.Positional → Projection →
  Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (i : Inputs p), EmptyMap p →
  ∀ (m : RoundingMode) (op : Str)
    (e l : Expr) (a : Number) (r : Option (Expr × Number)),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (.Regular (.Scalar (builtin m))) (arguments l r) →
    CallLowering.builtinName (.Regular (.Scalar (builtin m))) = op → l.kind = .Number a → literal r → Arity m r.isSome →
    ∀ limits, limitsOf p.environment = .ok limits →
    match stepLimit e l m r limits.steps false false false with
    | some d =>
      Program.evaluate p = .ok (.Err (.Diagnostic (mark i.source.source_id d))) ∧
        Program.evaluate_value p = .ok (.Err (.Runtime (.Diagnostic (mark i.source.source_id d))))
    | none =>
      (WideReads ∨ IsNarrow a ∧ (∀ pair ∈ r, IsNarrow pair.2)) → (¬ (IsNarrow a ∧ (∀ pair ∈ r, IsNarrow pair.2)) → WideCopyValue) →
      Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
      BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
      StoreContent p.program.origin.span op m a (r.map Prod.snd) →
        BothReturning (ConstantReturns p 0 ∧ (r.isSome → ConstantReturns p 1) ∧
          Stores p.program.origin.span op m a (r.map Prod.snd)) op p i m a (r.map Prod.snd)

theorem basic (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) :
    Checks.basic := by
  intro take arithmetic lib pos projection unset view heap p i empty m op e l a r
    compiled shape word lhs rhs arity limits cost
  have take' : ProgramTake := ProgramProof.program_take_of_slots take
  obtain ⟨ctx, created, _, poll⟩ := fresh unset view heap
  have eq : Program.evaluate p = Program.evaluate_with_context p none ctx := by
    simp only [Program.evaluate, created, Std.bind_ok]
  cases admission : stepLimit e l m r limits.steps false false false with
  | some d =>
    have run := context borrowed cloned rangeClone asRef take arithmetic lib pos projection
      p i empty ctx m op e l a r false compiled shape word lhs rhs arity poll limits cost
    have full : Program.evaluate p = .ok (.Err (.Diagnostic (mark i.source.source_id d))) := by
      rw [eq]
      simpa only [admission] using run
    exact ⟨full, (value_only p).2.2 _ full⟩
  | none =>
    intro reads _ storage option content
    have running : decision r false false false = false := by cases r <;> rfl
    have result := completed take' borrowed cloned rangeClone asRef arithmetic lib pos projection
      p i empty ctx m op e l a r Polls.fixed false false false compiled shape word lhs rhs arity poll
      (fun _ => poll) (fun _ _ _ => poll) limits cost admission running reads storage option content
    dsimp only at result
    rw [fixed_program] at result
    rw [← eq] at result
    unfold BothReturning ResultFor
    exact ResultAt.map result
      (fun ⟨d, fields, v⟩ => ⟨d, fields, ScalarEvaluation.projectPublishedRun (fun h => h.2.2) (invalid_value p d) v⟩)
      (fun ⟨d, fields, v⟩ => ⟨d, fields, ScalarEvaluation.projectPublishedRun (fun h => h.2.2) ((value_only p).2.1 d) v⟩)
      (fun ⟨d, fields, v⟩ => ⟨d, fields, ScalarEvaluation.projectPublishedRun (fun h => h.2.2) ((value_only p).2.1 d) v⟩)
      (fun q pub =>
        ⟨fun fit => by
          obtain ⟨n, held, classified, v⟩ := pub.1 fit
          exact ⟨n, held, classified,
            ScalarEvaluation.projectPublishedRun (fun h => h.2.2) ((value_only p).1 (.Number n)) v⟩,
          fun big => by
            obtain ⟨d, fields, v⟩ := pub.2 big
            exact ⟨d, fields, ScalarEvaluation.projectPublishedRun (fun h => h.2.2) ((value_only p).2.1 d) v⟩⟩)

theorem basicFromWords (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) :
    Checks.basicFromWords := by
  intro take calls
  exact basic borrowed cloned rangeClone asRef take calls.arithmetic

end
end Feelite.ProgramRound

#print axioms Feelite.ProgramRound.observed
#print axioms Feelite.ProgramRound.context
#print axioms Feelite.ProgramRound.basic
#print axioms Feelite.ProgramRound.observedFromWords
#print axioms Feelite.ProgramRound.contextFromWords
#print axioms Feelite.ProgramRound.basicFromWords
