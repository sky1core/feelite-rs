import ExpLogBoundary
import LinearProgramTranscendental
import ScalarCallBindings

namespace Feelite.ExpLogEvaluation

open Aeneas Aeneas.Std BoundarySpec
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
open OutcomeCall.«syntax».names (TranscendentalBuiltin)
open DecimalStorage (Fits)
open ProgramTranscendental (FullAt BothRun BasicAfterLimit Refusal InvalidArgument CallReturns CallContent)
open DivisionSpec (FixedExactDecimal)
open feelite.feelite_decnum (DecimalScale)
open ExpLogBoundary (ExpContracts LogContracts High Exponential Logarithm)
open RestatementView (StoredValue stored Run CloneReturns)
open OperandCall.value (Value)
open feelite_decnum.fixed_exp_log (decimal_exp decimal_log)
open StackExtract.eval.builtin_transcendental (exp)
open private storageValue from RootDispatch

noncomputable section

def TooLarge : Refusal := fun d op id span => ProgramProof.RangeReport d op id span .Overflow

def Evaluated (f : TranscendentalBuiltin)
    (bad : DecimalScale → StoredValue → Prop)
    (refused : Refusal) (valid : DecimalScale → FixedExactDecimal → FixedExactDecimal → Prop) : Prop :=
  SlotsTake → Library → ScalarFrames.Positional → Projection →
  ∀ (p : Program) (i : Inputs p) (op : Str) (e l : Expr) (a : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (.Regular (.Transcendental f)) (unaryArgs l) →
    CallLowering.builtinName (.Regular (.Transcendental f)) = op → l.kind = .Number a →
    let view := stored a
    (scaleOf p.environment).val ≤ 38 → Fits 38 (value view) →
    let s := scaleOf p.environment
    let result := FullAt op p i (bad s view) refused (valid s view.1)
    let returns := CallReturns p (bad s view) (valid s view.1)
    let content := CallContent a (bad s view) (valid s view.1)
    (∀ (ctx : EvaluationContext) (polls : Polls) (x y : Bool),
      polls 0#u32 ctx = .ok x → (x = false → polls 1#u32 ctx = .ok y) →
      ∀ (limits : EvaluationLimits), limitsOf p.environment = .ok limits →
      let out := Program.evaluate_with_context.observed polls p none ctx
      match oneLimit e l (.Regular (.Transcendental f)) limits.steps x y with
      | some d => out = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
      | none =>
        match firstReply x y false with
        | false => content → Run returns out (fun r => result (.ok r))
        | true =>
          (x = true → out = .ok (.Err .Cancelled)) ∧
          (x = false →
            Run (ConstantReturns p.program.constants.val 0) out
              (· = .Err .Cancelled))) ∧
    (∀ (ctx : EvaluationContext) (reply : Bool), EvaluationContext.is_cancelled ctx = .ok reply →
      ∀ (limits : EvaluationLimits), limitsOf p.environment = .ok limits →
      let out := Program.evaluate_with_context p none ctx
      match reply with
      | false =>
        match oneLimit e l (.Regular (.Transcendental f)) limits.steps false false with
        | some d => out = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
        | none => content → Run returns out (fun r => result (.ok r))
      | true => out = .ok (.Err .Cancelled)) ∧
    (Unset → Viewed (none : Option CancellationSignal) → (∃ n, DefaultStorage = .ok n) →
      ∀ (limits : EvaluationLimits), limitsOf p.environment = .ok limits →
      content → BasicAfterLimit i.source.source_id p (oneLimit e l (.Regular (.Transcendental f)) limits.steps false false)
        (BothRun op p i (bad s view) refused (valid s view.1) returns))

def Checks.logarithm : Prop :=
  Evaluated .Log (fun _ v => value v ≤ 0) InvalidArgument Logarithm

def Checks.exponential : Prop :=
  Evaluated .Exp (fun s v => High s v.1) TooLarge Exponential

def Checks.logarithmFromWords : Prop :=
  Text → ExpLogKernelCalls.LogCalls → (PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True) → NumericBinding.Library →
    TranscendentalCaller.ThenSome →
    CallLowering.BorrowedNone → CallLowering.ClonedNone →
    ScheduledCallInstructions.RangeCloned → ScheduledCallInstructions.AsRefNone → Checks.logarithm


def Checks.exponentialFromWords : Prop :=
  Text → ExpLogKernelCalls.Calls → (PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True) → NumericBinding.Library →
    CallLowering.BorrowedNone → CallLowering.ClonedNone →
    ScheduledCallInstructions.RangeCloned → ScheduledCallInstructions.AsRefNone → Checks.exponential


theorem evaluated_of_observed {f : TranscendentalBuiltin}
    {bad : DecimalScale → StoredValue → Prop} {refused : Refusal}
    {valid : DecimalScale → FixedExactDecimal → FixedExactDecimal → Prop}
    (observe : SlotsTake → Library → ScalarFrames.Positional → Projection →
      ∀ (p : Program) (i : Inputs p) (op : Str) (e l : Expr) (a : Number),
        LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
        e.kind = .Builtin (.Regular (.Transcendental f)) (unaryArgs l) →
        CallLowering.builtinName (.Regular (.Transcendental f)) = op → l.kind = .Number a →
        let view := stored a
        let s := scaleOf p.environment
        s.val ≤ 38 → Fits 38 (value view) →
        ∀ (ctx : EvaluationContext) (polls : Polls) (x y : Bool),
          polls 0#u32 ctx = .ok x → (x = false → polls 1#u32 ctx = .ok y) →
          ∀ (limits : EvaluationLimits), limitsOf p.environment = .ok limits →
          let out := Program.evaluate_with_context.observed polls p none ctx
          match oneLimit e l (.Regular (.Transcendental f)) limits.steps x y with
          | some d => out = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
          | none =>
            match firstReply x y false with
            | false => CallContent a (bad s view) (valid s view.1) →
              Run (CallReturns p (bad s view) (valid s view.1)) out
                (fun r => FullAt op p i (bad s view) refused (valid s view.1) (.ok r))
            | true =>
              (x = true → out = .ok (.Err .Cancelled)) ∧
              (x = false →
                Run (ConstantReturns p.program.constants.val 0) out (· = .Err .Cancelled))) :
    Evaluated f bad refused valid := by
  intro take library pos projection p i op e l a compiled shape operationName lhs
  dsimp only
  intro scale fits
  have observed ctx := observe take library pos projection p i op e l a compiled shape operationName lhs scale fits ctx
  have contextual (ctx : EvaluationContext) (limits : EvaluationLimits) (configured : limitsOf p.environment = .ok limits) := ProgramTranscendental.contextFromObserved p ctx i.source.source_id
    (fun out => CallContent a (bad (scaleOf p.environment) (stored a))
        (valid (scaleOf p.environment) (stored a).1) →
      Run (CallReturns p (bad (scaleOf p.environment) (stored a))
          (valid (scaleOf p.environment) (stored a).1)) out
        (fun r => FullAt op p i (bad (scaleOf p.environment) (stored a)) refused
          (valid (scaleOf p.environment) (stored a).1) (.ok r)))
    (ConstantReturns p.program.constants.val 0)
    (oneLimit e l (.Regular (.Transcendental f)) limits.steps) rfl
    (fun polls x y first second => observed ctx polls x y first second limits configured)
  refine ⟨observed, ?_, ?_⟩
  · intro ctx reply checked limits configured
    cases reply <;> exact contextual ctx limits configured _ checked
  · intro unset signal heap limits configured content
    refine ProgramTranscendental.basicFromContext p i op _ refused _ _
      (oneLimit e l (.Regular (.Transcendental f)) limits.steps false false) ?_ unset signal heap
    intro ctx checked
    have out := contextual ctx limits configured false checked
    cases admission : oneLimit e l (.Regular (.Transcendental f)) limits.steps false false
    · rw [admission] at out
      exact out content
    · simpa only [admission] using out

theorem logarithm :
  Text → LogContracts →
    CallLowering.BorrowedNone → CallLowering.ClonedNone →
    ScheduledCallInstructions.RangeCloned → ScheduledCallInstructions.AsRefNone → Checks.logarithm := by
  intro text lib borrowed cloned rangeClone asRef
  apply evaluated_of_observed
  intro take library pos projection p i op e l a compiled shape operationName lhs
  dsimp only
  intro scale fits ctx polls x y first second limits configured
  refine ProgramTranscendental.observed borrowed cloned rangeClone asRef library take pos projection
    text lib.digits p i e l .Log a op compiled shape operationName lhs (value (stored a) ≤ 0)
    InvalidArgument (Logarithm (scaleOf p.environment) (stored a).1)
    (Logarithm (scaleOf p.environment) (stored a).1)
    (toStr "INVALID_ARGUMENT") (toStr "log is defined only for values greater than zero")
    (fun _ report _ => report) ?_ ctx polls x y first second limits configured
  intro read
  let s := scaleOf p.environment
  let span := p.program.origin.span
  have slots : RestatementView.ValidSlots emptyWideSlots := by
    change (0 : Nat) < 8
    decide
  refine ⟨fun negative => ?_, fun accepted => ?_⟩
  · exact ExpLogDispatch.log_invalid lib.binding text lib.choose emptyWideSlots s op span a
      (stored a) slots rfl negative read
  · have positive : 0 < value (stored a) := lt_of_not_ge accepted
    have result := ExpLogBoundary.logarithm lib text emptyWideSlots s op span a (stored a) slots rfl read scale
      (by rw [← storageValue]; exact fits.widen (by decide))
    obtain ⟨v, spec, _⟩ := result.2 (by rw [← storageValue]; exact positive)
    refine ⟨v, spec, spec, spec.2.2, ?_⟩
    simpa only [spec.2.1, Std.bind_ok] using
      ExpLogDispatch.logarithm lib.binding lib.choose emptyWideSlots s op span a (stored a)
        rfl read positive

theorem exponential :
  Text → ExpContracts →
    CallLowering.BorrowedNone → CallLowering.ClonedNone →
    ScheduledCallInstructions.RangeCloned → ScheduledCallInstructions.AsRefNone → Checks.exponential := by
  intro text lib borrowed cloned rangeClone asRef
  apply evaluated_of_observed
  intro take library pos projection p i op e l a compiled shape operationName lhs
  dsimp only
  intro scale fits ctx polls x y first second limits configured
  refine ProgramTranscendental.observed borrowed cloned rangeClone asRef library take pos projection
    text lib.digits p i e l .Exp a op compiled shape operationName lhs (High (scaleOf p.environment) (stored a).1)
    TooLarge (Exponential (scaleOf p.environment) (stored a).1)
    (Exponential (scaleOf p.environment) (stored a).1)
    (toStr "NUMBER_OVERFLOW") (toStr "the numeric value is outside the supported range")
    (fun _ report message => report.range message) ?_ ctx polls x y first second limits configured
  intro read
  let s := scaleOf p.environment
  let span := p.program.origin.span
  have slots : RestatementView.ValidSlots emptyWideSlots := by
    change (0 : Nat) < 8
    decide
  have result := ExpLogBoundary.exponential lib text emptyWideSlots s op span a (stored a) slots rfl read
    scale (fits.widen (by decide))
  refine ⟨result.2.1, fun accepted => ?_⟩
  obtain ⟨v, spec, _⟩ := result.2.2.2.1 accepted
  refine ⟨v, spec, spec, spec.2.2, ?_⟩
  simpa only [exp, spec.2.1, Std.bind_ok, core.result.Result.map_err] using
    ExpLogDispatch.exponential lib.binding emptyWideSlots s op span a (stored a) rfl read

theorem logarithmFromWords :
  Text → ExpLogKernelCalls.LogCalls → RootDispatch.StorageDigitContracts → NumericBinding.Library →
    TranscendentalCaller.ThenSome →
    CallLowering.BorrowedNone → CallLowering.ClonedNone →
    ScheduledCallInstructions.RangeCloned → ScheduledCallInstructions.AsRefNone → Checks.logarithm := by
  intro text calls digits binding choose
  exact logarithm text (ExpLogBoundary.logContracts calls digits binding choose)

theorem exponentialFromWords :
  Text → ExpLogKernelCalls.Calls → RootDispatch.StorageDigitContracts → NumericBinding.Library →
    CallLowering.BorrowedNone → CallLowering.ClonedNone →
    ScheduledCallInstructions.RangeCloned → ScheduledCallInstructions.AsRefNone → Checks.exponential := by
  intro text calls digits binding
  exact exponential text (ExpLogBoundary.expContracts calls digits binding)

end
end Feelite.ExpLogEvaluation

#print axioms Feelite.ExpLogEvaluation.logarithm
#print axioms Feelite.ExpLogEvaluation.exponential
#print axioms Feelite.ExpLogEvaluation.logarithmFromWords
#print axioms Feelite.ExpLogEvaluation.exponentialFromWords
