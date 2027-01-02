import LinearProgramTranscendental
import RootDispatch
import ScalarCallBindings

namespace Feelite.RootEvaluation

open Aeneas Aeneas.Std
open BoundarySpec
open ProgramExtract
open program (Program)
open environment (EvaluationLimits)
open evaluation_context (CancellationSignal EvaluationContext)
open ProgramProof
open ProgramProof (SlotsTake)
open CProgramEntry (ConstantReturns)
open PowerBudgetExtract (Polls)
open PowerDiagnostics (Text)
open CallLowering (Library unaryArgs)
open ScalarEvaluation (firstReply oneLimit)
open LinearScalarExtract.eval.linear (LinearProgram)
open ExactOperators (Projection)
open OutcomeCall.«syntax».ast (Expr)
open DecimalStorage (Fits)
open ProgramTranscendental (FullAt BothRun BasicAfterLimit InvalidArgument CallReturns CallContent)
open RestatementView (stored Run CloneReturns)
open ScalarArguments (single)
open OperandCall.value (Value)
open private sqrt_run storageValue from RootDispatch

noncomputable section

def Checks.observed : Prop :=
  SlotsTake →
    ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (op : Str) (e l : Expr) (a : Number) (polls : Polls) (x y : Bool),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (.Regular (.Transcendental .Sqrt)) (unaryArgs l) →
    CallLowering.builtinName (.Regular (.Transcendental .Sqrt)) = op → l.kind = .Number a →
    let view := stored a
    (scaleOf p.environment).val ≤ 38 → Fits 38 (value view) →
    polls 0#u32 ctx = .ok x → (x = false → polls 1#u32 ctx = .ok y) →
    ∀ limits, limitsOf p.environment = .ok limits →
    let out := Program.evaluate_with_context.observed polls p none ctx
    match oneLimit e l (.Regular (.Transcendental .Sqrt)) limits.steps x y with
    | some d => out = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
    | none =>
      match firstReply x y false with
      | false =>
          let result := RootDispatch.RootReport p.program.origin.span op (scaleOf p.environment) view.1
          CallContent a (value view < 0) result →
          Run (CallReturns p (value view < 0) result) out
            (fun r => FullAt op p i (value view < 0) InvalidArgument (RootDispatch.Root (scaleOf p.environment) (value view)) (.ok r))
      | true =>
          (x = true → out = .ok (.Err .Cancelled)) ∧
          (x = false →
            Run (ConstantReturns p.program.constants.val 0) out
              (· = .Err .Cancelled))

def Checks.observedFromWords : Prop :=
  Text → AggregateArithmetic.Calls → TranscendentalCaller.ThenSome → (PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True) →
    NumericBinding.Library → Library → ScalarFrames.Positional → Projection →
    CallLowering.BorrowedNone → CallLowering.ClonedNone →
    ScheduledCallInstructions.RangeCloned → ScheduledCallInstructions.AsRefNone →
    Checks.observed

def Checks.context : Prop :=
  SlotsTake →
    ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (op : Str) (e l : Expr) (a : Number) (reply : Bool),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (.Regular (.Transcendental .Sqrt)) (unaryArgs l) →
    CallLowering.builtinName (.Regular (.Transcendental .Sqrt)) = op → l.kind = .Number a →
    let view := stored a
    (scaleOf p.environment).val ≤ 38 → Fits 38 (value view) →
    EvaluationContext.is_cancelled ctx = .ok reply →
    ∀ limits, limitsOf p.environment = .ok limits →
    let out := Program.evaluate_with_context p none ctx
    match reply with
    | false =>
      match oneLimit e l (.Regular (.Transcendental .Sqrt)) limits.steps false false with
      | some d => out = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
      | none =>
          let result := RootDispatch.RootReport p.program.origin.span op (scaleOf p.environment) view.1
          CallContent a (value view < 0) result →
          Run (CallReturns p (value view < 0) result) out
            (fun r => FullAt op p i (value view < 0) InvalidArgument (RootDispatch.Root (scaleOf p.environment) (value view)) (.ok r))
    | true => out = .ok (.Err .Cancelled)

def Checks.contextFromWords : Prop :=
  Text → AggregateArithmetic.Calls → TranscendentalCaller.ThenSome → (PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True) →
    NumericBinding.Library → Library → ScalarFrames.Positional → Projection →
    CallLowering.BorrowedNone → CallLowering.ClonedNone →
    ScheduledCallInstructions.RangeCloned → ScheduledCallInstructions.AsRefNone →
    Checks.context

def Checks.basic : Prop :=
  SlotsTake →
    Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (i : Inputs p)
    (op : Str) (e l : Expr) (a : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (.Regular (.Transcendental .Sqrt)) (unaryArgs l) →
    CallLowering.builtinName (.Regular (.Transcendental .Sqrt)) = op → l.kind = .Number a →
    let view := stored a
    (scaleOf p.environment).val ≤ 38 → Fits 38 (value view) →
    ∀ limits, limitsOf p.environment = .ok limits →
    let result := RootDispatch.RootReport p.program.origin.span op (scaleOf p.environment) view.1
    CallContent a (value view < 0) result →
    BasicAfterLimit i.source.source_id p (oneLimit e l (.Regular (.Transcendental .Sqrt)) limits.steps false false)
      (BothRun op p i (value view < 0) InvalidArgument (RootDispatch.Root (scaleOf p.environment) (value view))
        (CallReturns p (value view < 0) result))

def Checks.basicFromWords : Prop :=
  Text → AggregateArithmetic.Calls → TranscendentalCaller.ThenSome → (PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True) →
    NumericBinding.Library → Library → ScalarFrames.Positional → Projection →
    CallLowering.BorrowedNone → CallLowering.ClonedNone →
    ScheduledCallInstructions.RangeCloned → ScheduledCallInstructions.AsRefNone →
    Checks.basic

theorem context_of_observed (observe : Checks.observed) : Checks.context := by
  intro take p i ctx op e l a reply compiled shape operationName lhs
  dsimp only
  intro scale fits checked limits configured
  have result := ProgramTranscendental.contextFromObserved p ctx i.source.source_id
    (fun out => CallContent a (value (stored a) < 0)
        (RootDispatch.RootReport p.program.origin.span op (scaleOf p.environment) (stored a).1) →
      Run (CallReturns p (value (stored a) < 0)
          (RootDispatch.RootReport p.program.origin.span op (scaleOf p.environment) (stored a).1)) out
        (fun r => FullAt op p i (value (stored a) < 0) InvalidArgument
          (RootDispatch.Root (scaleOf p.environment) (value (stored a))) (.ok r)))
    (ConstantReturns p.program.constants.val 0)
    (oneLimit e l (.Regular (.Transcendental .Sqrt)) limits.steps) rfl
    (fun polls x y first second =>
      observe take p i ctx op e l a polls x y compiled shape operationName lhs scale fits first second limits configured)
    reply checked
  cases reply <;> exact result

theorem basic_of_context (context : Checks.context) : Checks.basic := by
  intro take unset signal heap p i op e l a compiled shape operationName lhs
  dsimp only
  intro scale fits limits configured content
  apply ProgramTranscendental.basicFromContext p i op (value (stored a) < 0)
    InvalidArgument (RootDispatch.Root (scaleOf p.environment) (value (stored a))) _
    (oneLimit e l (.Regular (.Transcendental .Sqrt)) limits.steps false false) _ unset signal heap
  intro ctx checked
  have out := context take p i ctx op e l a false compiled shape operationName lhs scale fits checked limits configured
  cases decision : oneLimit e l (.Regular (.Transcendental .Sqrt)) limits.steps false false
  · rw [decision] at out
    exact out content
  · simpa only [decision] using out

theorem computed (text : Text) (root : RootDispatch.Contracts) (p : Program) (a : Number) (op : Str)
    (scale : (scaleOf p.environment).val ≤ 38) (fits : Fits 38 (value (stored a))) :
    (RestatementView.IsNarrow a ∨ RestatementView.WideReads) →
    let s := scaleOf p.environment
    let span := p.program.origin.span
    let raw := StackExtract.eval.builtin_transcendental.evaluate emptyWideSlots
      s .Sqrt op span (single (.Number a))
    (value (stored a) < 0 → raw = .ok (.Err (RootDispatch.negativeError span op), emptyWideSlots)) ∧
    (¬ value (stored a) < 0 → ∃ v, RootDispatch.RootReport span op s (stored a).1 v ∧
      RootDispatch.Root s (value (stored a)) v ∧ Fits 76 (PublicClassificationSpec.valueOf v) ∧
      raw = DecimalRootCaller.publishAs Value.Number emptyWideSlots span op v) := by
  intro read
  dsimp only
  let s := scaleOf p.environment
  let span := p.program.origin.span
  have slots : RestatementView.ValidSlots emptyWideSlots := by
    change (0 : Nat) < 8
    decide
  refine ⟨fun negative => ?_, fun accepted => ?_⟩
  · exact RootDispatch.negative root.binding text root.choose emptyWideSlots s op span a
      (stored a) slots rfl (by rw [← storageValue]; exact negative) read
  · obtain ⟨v, report, theoremRoot, _⟩ := RootDispatch.nonnegative root emptyWideSlots s op span a
      slots read scale (fits.widen (by decide)) (le_of_not_gt accepted)
    refine ⟨v, report, theoremRoot, theoremRoot.1, ?_⟩
    obtain ⟨input, guard, kernel⟩ := report
    simpa only [kernel, Std.bind_ok] using
      sqrt_run root.binding emptyWideSlots s op span a (stored a).1 input read rfl guard

theorem observed :
  Text → RootDispatch.Contracts → Library → ScalarFrames.Positional → Projection →
    CallLowering.BorrowedNone → CallLowering.ClonedNone →
    ScheduledCallInstructions.RangeCloned → ScheduledCallInstructions.AsRefNone →
    Checks.observed := by
  intro text root library pos projection borrowed cloned rangeClone asRef take
    p i ctx op e l a polls x y compiled shape operationName lhs
  dsimp only
  intro scale fits first second limits configured
  refine ProgramTranscendental.observed borrowed cloned rangeClone asRef library take pos projection
    text root.digits p i e l .Sqrt a op compiled shape operationName lhs (value (stored a) < 0)
    InvalidArgument (RootDispatch.RootReport p.program.origin.span op (scaleOf p.environment) (stored a).1)
    (RootDispatch.Root (scaleOf p.environment) (value (stored a)))
    (toStr "INVALID_ARGUMENT") (toStr "sqrt is defined only for values at least zero")
    (fun _ report _ => report) (computed text root p a op scale fits) ctx polls x y first second limits configured

theorem context :
  Text → RootDispatch.Contracts → Library → ScalarFrames.Positional → Projection →
    CallLowering.BorrowedNone → CallLowering.ClonedNone →
    ScheduledCallInstructions.RangeCloned → ScheduledCallInstructions.AsRefNone →
    Checks.context := by
  intro text root library pos projection borrowed cloned rangeClone asRef
  exact context_of_observed (observed text root library pos projection borrowed cloned rangeClone asRef)

theorem basic :
  Text → RootDispatch.Contracts → Library → ScalarFrames.Positional → Projection →
    CallLowering.BorrowedNone → CallLowering.ClonedNone →
    ScheduledCallInstructions.RangeCloned → ScheduledCallInstructions.AsRefNone →
    Checks.basic := by
  intro text root library pos projection borrowed cloned rangeClone asRef
  exact basic_of_context (context text root library pos projection borrowed cloned rangeClone asRef)

theorem observedFromWords :
  Text → AggregateArithmetic.Calls → TranscendentalCaller.ThenSome → RootDispatch.StorageDigitContracts →
    NumericBinding.Library → Library → ScalarFrames.Positional → Projection →
    CallLowering.BorrowedNone → CallLowering.ClonedNone →
    ScheduledCallInstructions.RangeCloned → ScheduledCallInstructions.AsRefNone →
    Checks.observed := by
  intro text arithmetic choose digits binding
  exact observed text (RootDispatch.contracts arithmetic choose digits binding)

theorem contextFromWords :
  Text → AggregateArithmetic.Calls → TranscendentalCaller.ThenSome → RootDispatch.StorageDigitContracts →
    NumericBinding.Library → Library → ScalarFrames.Positional → Projection →
    CallLowering.BorrowedNone → CallLowering.ClonedNone →
    ScheduledCallInstructions.RangeCloned → ScheduledCallInstructions.AsRefNone →
    Checks.context := by
  intro text arithmetic choose digits binding
  exact context text (RootDispatch.contracts arithmetic choose digits binding)

theorem basicFromWords :
  Text → AggregateArithmetic.Calls → TranscendentalCaller.ThenSome → RootDispatch.StorageDigitContracts →
    NumericBinding.Library → Library → ScalarFrames.Positional → Projection →
    CallLowering.BorrowedNone → CallLowering.ClonedNone →
    ScheduledCallInstructions.RangeCloned → ScheduledCallInstructions.AsRefNone →
    Checks.basic := by
  intro text arithmetic choose digits binding
  exact basic text (RootDispatch.contracts arithmetic choose digits binding)

end
end Feelite.RootEvaluation

#print axioms Feelite.RootEvaluation.observed
#print axioms Feelite.RootEvaluation.context
#print axioms Feelite.RootEvaluation.basic
#print axioms Feelite.RootEvaluation.observedFromWords
#print axioms Feelite.RootEvaluation.contextFromWords
#print axioms Feelite.RootEvaluation.basicFromWords
