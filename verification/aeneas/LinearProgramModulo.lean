import CProgramEntry
import ScalarPairPublic
import NumericBinding
import ScalarModulo
import ScalarCallBindings

namespace Feelite.ProgramModulo

open ProgramExtract.environment (EvaluationLimits)

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage
open PowerBudgetExtract (Polls)
open PowerDiagnostics (Text)
open CallLowering (Library binaryArgs)
open LinearScalarExtract.eval.linear (LinearProgram)
open ExactOperators (Projection)
open OutcomeCall.«syntax».ast (Expr)
open ProgramExtract
open program (Program)
open evaluation_context (EvaluationContext CancellationSignal)
open feelite.diagnostic (Diagnostic)
open ProgramProof
open ProgramDivision (Published)
open ScalarEvaluation (firstReply twoLimit)
open ScalarDivision (pair)
open OperandCall.value (Value)
open DecimalStorage (Fits)

noncomputable section

open RestatementView (stored IsNarrow SelectsNarrow WideReads WideCopyValue WideNewValue StoreReturnsFor Run)

def ResultAt (op : Str) (id : Label) (span : Span) (a b : Number)
    (accept : Number → Prop) (reject : Diagnostic → Prop) : Prop :=
  let r := BoundarySpec.remainder (BoundarySpec.value (stored a)) (BoundarySpec.value (stored b))
  (BoundarySpec.value (stored b) = 0 → ∃ d, Reports d op id span (toStr "DIVISION_BY_ZERO") ∧ reject d) ∧
  (BoundarySpec.value (stored b) ≠ 0 → Fits 76 r → Published op id span r accept reject) ∧
  (BoundarySpec.value (stored b) ≠ 0 → ¬ Fits 76 r → ∃ d, RangeReport d op id span .Overflow ∧ reject d)

def FullAt (op : Str) (p : Program) (i : Inputs p) (a b : Number) (out : StackDelivery.Returned) : Prop :=
  ResultAt op i.source.source_id p.program.origin.span a b
    (fun n => out = .ok (.Ok (.Value (.Number n))))
    (fun d => out = .ok (.Ok (.NullWithError d)))

def Both (op : Str) (p : Program) (i : Inputs p) (a b : Number) : Prop :=
  ResultAt op i.source.source_id p.program.origin.span a b
    (fun n => Program.evaluate p = .ok (.Ok (.Value (.Number n))) ∧
      Program.evaluate_value p = .ok (.Ok (.Number n)))
    (fun d => Program.evaluate p = .ok (.Ok (.NullWithError d)) ∧
      Program.evaluate_value p = .ok (.Err (.Diagnostic d)))

noncomputable def kernel (a b : Number) := do
  let left ← feelite.number.Number.exact_operand_ref a
  let right ← feelite.number.Number.exact_operand_ref b
  feelite.feelite_decnum.fixed_modulo.decimal_modulo left right

def Stores (a b : Number) : Prop :=
  ∀ d, kernel a b = .ok (.Ok d) →
    let choice := match d with
      | .Narrow n => feelite.number.decimal_text.stored_narrow_number n
      | .Wide f => feelite.number.decimal_text.stored_number f
    SelectsNarrow (RestatementView.toFixed d) ∨
      ∀ w, choice = .ok (some (.Wide w)) → StoreReturnsFor w

def StoreContent (a b : Number) : Prop :=
  ∀ d, kernel a b = .ok (.Ok d) →
    ¬ RestatementView.SelectsNarrow (RestatementView.toFixed d) → WideNewValue ∧ WideCopyValue ∧ WideReads

def BothReturning (returns : Prop) (op : Str) (p : Program) (i : Inputs p) (a b : Number) : Prop :=
  ResultAt op i.source.source_id p.program.origin.span a b
    (fun n => Run returns (Program.evaluate p) (· = .Ok (.Value (.Number n))) ∧
      Run returns (Program.evaluate_value p) (· = .Ok (.Number n)))
    (fun d => Run returns (Program.evaluate p) (· = .Ok (.NullWithError d)) ∧
      Run returns (Program.evaluate_value p) (· = .Err (.Diagnostic d)))

def Checks.observed : Prop :=
  ProgramProof.SlotsTake →
  Library → ScalarFrames.Positional → NumericBinding.Library → feelite.Feelite.DecimalModuloPremises.Contracts →
   Text → Projection →
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (op : Str) (e l r : Expr) (a b : Number) (polls : Polls) (x y z : Bool),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (.Regular (.Scalar .Modulo)) (binaryArgs l r) → CallLowering.builtinName (.Regular (.Scalar .Modulo)) = op →
    l.kind = .Number a → r.kind = .Number b →
    polls 0#u32 ctx = .ok x → (x = false → polls 1#u32 ctx = .ok y) →
    (x = false → y = false → polls 2#u32 ctx = .ok z) →
    ∀ limits, limitsOf p.environment = .ok limits →
    let out := Program.evaluate_with_context.observed polls p none ctx
    match twoLimit e l r (ScalarFrames.function .modulo) limits.steps x y z with
    | some d => out = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
    | none =>
      if x then out = .ok (.Err .Cancelled)
      else if y then Run (ConstantReturns p 0) out (· = .Err .Cancelled)
      else if z then Run (ConstantReturns p 0 ∧ ConstantReturns p 1) out (· = .Err .Cancelled)
      else (WideReads ∨ IsNarrow a ∧ IsNarrow b) → (¬ (IsNarrow a ∧ IsNarrow b) → WideCopyValue) →
        Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
        BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
        StoreContent a b →
        Run (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ Stores a b) out (fun result => FullAt op p i a b (.ok result))

def Checks.context : Prop :=
  ProgramProof.SlotsTake →
  Library → ScalarFrames.Positional → NumericBinding.Library → feelite.Feelite.DecimalModuloPremises.Contracts →
   Text → Projection →
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (reply : Bool)
    (op : Str) (e l r : Expr) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (.Regular (.Scalar .Modulo)) (binaryArgs l r) → CallLowering.builtinName (.Regular (.Scalar .Modulo)) = op →
    l.kind = .Number a → r.kind = .Number b → EvaluationContext.is_cancelled ctx = .ok reply →
    ∀ limits, limitsOf p.environment = .ok limits →
    let out := Program.evaluate_with_context p none ctx
    match twoLimit e l r (ScalarFrames.function .modulo) limits.steps reply reply reply with
    | some d => out = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
    | none =>
      if reply then out = .ok (.Err .Cancelled)
      else (WideReads ∨ IsNarrow a ∧ IsNarrow b) → (¬ (IsNarrow a ∧ IsNarrow b) → WideCopyValue) →
        Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
        BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
        StoreContent a b →
        Run (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ Stores a b) out (fun result => FullAt op p i a b (.ok result))

def Checks.basic : Prop :=
  ProgramProof.SlotsTake →
  Library → ScalarFrames.Positional → NumericBinding.Library → feelite.Feelite.DecimalModuloPremises.Contracts →
   Text → Projection →
  Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (i : Inputs p) (op : Str) (e l r : Expr) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (.Regular (.Scalar .Modulo)) (binaryArgs l r) → CallLowering.builtinName (.Regular (.Scalar .Modulo)) = op →
    l.kind = .Number a → r.kind = .Number b →
    ∀ limits, limitsOf p.environment = .ok limits →
    match twoLimit e l r (ScalarFrames.function .modulo) limits.steps false false false with
    | some d =>
      Program.evaluate p = .ok (.Err (.Diagnostic (mark i.source.source_id d))) ∧
        Program.evaluate_value p = .ok (.Err (.Runtime (.Diagnostic (mark i.source.source_id d))))
    | none =>
      (WideReads ∨ IsNarrow a ∧ IsNarrow b) →
        Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
        BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
        StoreContent a b →
        BothReturning (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ Stores a b) op p i a b

section

open Aeneas Aeneas.Std BoundarySpec DecimalStorage
open RestatementView (stored IsNarrow WideReads WideNewValue WideCopyValue StoreReturnsFor SelectsNarrow toFixed Run)
open ProgramProof
open ScalarDivision (pair arguments)
open ScalarModulo (remainderKernel)
open feelite.feelite_decnum (DecimalScale)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimal)
open feelite.Feelite
open OperandCall.value (Value)
open PowerDiagnostics (Text numeric overflow)



private theorem requiredRemainder (contracts : feelite.Feelite.DecimalModuloPremises.Contracts) (a b : Number)
    (reads : WideReads ∨ IsNarrow a ∧ IsNarrow b) {d : ExactDecimal}
    (computed : remainderKernel a b = .ok (.Ok d)) :
    PublicClassificationSpec.valueOf (toFixed d) = BoundarySpec.remainder (value (stored a)) (value (stored b)) := by
  let search : ExactComparisonPremiseModels.RPositionPremise NumberMagnitude.extractedRPosition := contracts.rPositionHolds
  have aRead := ExactDecimalRefFinalStatementTypes.exactOperandRef_holds search a
    (fun wide => reads.resolve_right (fun narrow => wide narrow.1))
  have bRead := ExactDecimalRefFinalStatementTypes.exactOperandRef_holds search b
    (fun wide => reads.resolve_right (fun narrow => wide narrow.2))
  unfold remainderKernel at computed
  rw [aRead, bRead] at computed
  obtain ⟨r, run, allowed⟩ :=
    feelite.decimalModulo_holds contracts (stored a).1 (stored b).1
  change DecimalModuloSpec.run (stored a).1 (stored b).1 = .ok (.Ok d) at computed
  have same := Result.ok_injective (run.symm.trans computed)
  subst r
  have checked := allowed.2
  change DecimalModuloSpec.exactValue (DecimalModuloSpec.toFixed d) = _ at checked
  rw [show DecimalModuloSpec.toFixed d = toFixed d by cases d <;> rfl, BoundaryModuloProof.value_eq,
    BoundaryModuloProof.value_eq, BoundaryModuloProof.value_eq, BoundaryModuloProof.remainder_eq] at checked
  exact checked

private theorem evaluationStores (s : DecimalScale) (span : Span) (op : Str) (a b : Number) (d : ExactDecimal)
    (admitted : arguments span op (pair (.Number a) (.Number b)) = .ok (.Ok ()))
    (computed : remainderKernel a b = .ok (.Ok d)) :
    ScalarExtract.eval.builtin_scalar.evaluate emptyWideSlots s .Modulo op
      (pair (.Number a) (.Number b)) span =
      OperatorOperands.wrap (feelite.eval.numeric.store_exact emptyWideSlots span op d) := by
  have called := ScalarModulo.dispatch emptyWideSlots s op (some a) (some b) span
  unfold arguments at admitted
  simp only [OperatorOperands.inject, admitted, Std.bind_ok] at called
  rw [called, BoundaryModuloProof.unfolded]
  unfold remainderKernel at computed
  obtain ⟨left, ha, rest⟩ := NumberStorageProof.bind_returned computed
  obtain ⟨right, hb, hd⟩ := NumberStorageProof.bind_returned rest
  simp only [ha, hb, hd, Std.bind_ok]

theorem calculatedFromEmpty (text : Text) (arithmetic : feelite.Feelite.DecimalModuloPremises.Contracts)
    (storage : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True)
    (option : NumberStorageSpec.StoreExactPremises)
    (s : DecimalScale) (op : Str) (a b : Number) (span : Span)
    (reads : WideReads ∨ IsNarrow a ∧ IsNarrow b)
    (admitted : arguments span op (pair (.Number a) (.Number b)) = .ok (.Ok ()))
    (content : ∀ d, remainderKernel a b = .ok (.Ok d) → ¬ SelectsNarrow (toFixed d) →
      WideNewValue ∧ WideCopyValue ∧ WideReads) :
    let r := BoundarySpec.remainder (value (stored a)) (value (stored b))
    let evaluation := ScalarExtract.eval.builtin_scalar.evaluate emptyWideSlots s .Modulo op
      (pair (.Number a) (.Number b)) span
    (value (stored b) = 0 → evaluation = .ok (.Err (numeric span op (toStr "DIVISION_BY_ZERO")
      (toStr "modulo is undefined for a zero divisor")), emptyWideSlots)) ∧
    (value (stored b) ≠ 0 → Fits 76 r →
      ∃ d, remainderKernel a b = .ok (.Ok d) ∧ ∃ n, Holds (stored n) r ∧
        (WideReads ∨ IsNarrow n) ∧
        Run (SelectsNarrow (toFixed d) ∨
          ∀ w, (match d with
            | .Narrow f => feelite.number.decimal_text.stored_narrow_number f
            | .Wide f => feelite.number.decimal_text.stored_number f) = .ok (some (.Wide w)) → StoreReturnsFor w)
          evaluation (fun (v, _) => v = .Ok (.Number n))) ∧
    (value (stored b) ≠ 0 → ¬ Fits 76 r → evaluation = .ok (.Err (overflow span op), emptyWideSlots)) := by
  have remainder := ScalarModulo.remainder text arithmetic storage emptyWideSlots s op a b span reads admitted
  simp only [BoundaryFinalStatementTypes.storage_value_eq] at remainder
  refine ⟨remainder.1, ?_, fun nz fit => remainder.2.2 nz (fun _ => option) fit⟩
  intro nz fit
  obtain ⟨d, computed, _⟩ := remainder.2.1 nz (fun _ => option) fit
  have valueEq := requiredRemainder arithmetic a b reads computed
  have holds76 : Fits 76 (RestatementView.value (toFixed d)) := by
    rw [BoundaryFinalStatementTypes.storage_value_eq, valueEq]
    exact fit
  obtain ⟨n, held, narrowN, storedValue⟩ :=
    ScalarEvaluation.storeExactFromEmpty option storage span op d holds76 (fun h => (content d computed h).1)
  refine ⟨d, computed, n, valueEq ▸ held, ?_, ?_⟩
  · by_cases narrow : SelectsNarrow (toFixed d)
    · exact Or.inr (narrowN narrow)
    · exact Or.inl (content d computed narrow).2.2
  · rw [evaluationStores s span op a b d admitted computed]
    exact storedValue

end

private theorem ResultAt.map {op : Str} {id : Label} {span : Span} {a b : Number}
    {accept accept' : Number → Prop} {reject reject' : Diagnostic → Prop}
    (reported : ResultAt op id span a b accept reject)
    (onValue : ∀ n, accept n → accept' n) (onDiagnostic : ∀ d, reject d → reject' d) :
    ResultAt op id span a b accept' reject' := by
  have failure {P : Diagnostic → Prop} (h : ∃ d, P d ∧ reject d) : ∃ d, P d ∧ reject' d := by
    obtain ⟨d, description, rejected⟩ := h
    exact ⟨d, description, onDiagnostic d rejected⟩
  refine ⟨fun zero => failure (reported.1 zero), ?_, fun nz fit => failure (reported.2.2 nz fit)⟩
  intro nz fit
  have result := reported.2.1 nz fit
  refine ⟨?_, fun big => failure (result.2 big)⟩
  intro small
  obtain ⟨n, held, classified, accepted⟩ := result.1 small
  exact ⟨n, held, classified, onValue n accepted⟩

private theorem completed (take : ProgramTake)
    (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone)
    (lib : Library) (pos : ScalarFrames.Positional) (binding : NumericBinding.Library)
    (arithmetic : feelite.Feelite.DecimalModuloPremises.Contracts)
    (text : Text) (projection : Projection)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (op : Str) (e l r : Expr)
    (a b : Number) (polls : Polls) (x y z : Bool)
    (compiled : LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program)
    (shape : e.kind = .Builtin (.Regular (.Scalar .Modulo)) (binaryArgs l r))
    (word : CallLowering.builtinName (.Regular (.Scalar .Modulo)) = op)
    (lhs : l.kind = .Number a) (rhs : r.kind = .Number b)
    (c₁ : polls 0#u32 ctx = .ok x) (c₂ : x = false → polls 1#u32 ctx = .ok y)
    (c₃ : x = false → y = false → polls 2#u32 ctx = .ok z)
    (limits : EvaluationLimits) (cost : limitsOf p.environment = .ok limits)
    (admission : twoLimit e l r (ScalarFrames.function .modulo) limits.steps x y z = none)
    (running : firstReply x y z = false)
    (reads : WideReads ∨ IsNarrow a ∧ IsNarrow b)
    (storage : Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True)
    (option : BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse)
    (content : StoreContent a b) :
    let out := Program.evaluate_with_context.observed polls p none ctx
    ResultAt op i.source.source_id p.program.origin.span a b
      (fun n => Run (Stores a b) out (· = .Ok (.Value (.Number n))))
      (fun d => Run (Stores a b) out (· = .Ok (.NullWithError d))) := by
  let out := Program.evaluate_with_context.observed polls p none ctx
  let raw := ScalarExtract.eval.builtin_scalar.evaluate emptyWideSlots (scaleOf p.environment)
    .Modulo op (pair (.Number a) (.Number b)) p.program.origin.span
  have delivery := ScalarEvaluation.deliver take borrowed cloned rangeClone asRef lib pos p i ctx .modulo
    op e l r a b polls x y z compiled shape word lhs rhs c₁ c₂ c₃ limits cost text
  rw [admission, running] at delivery
  obtain ⟨origin, ready⟩ := delivery
  have reflect := ScalarEvaluation.scalarPairReturned take borrowed cloned rangeClone asRef lib pos p i ctx .Modulo
    e l r op a b polls x y z compiled shape word lhs rhs c₁ c₂ c₃ limits cost admission running
  have report {code msg : Str}
      (h : raw = .ok (.Err (PowerDiagnostics.numeric p.program.origin.span op code msg), emptyWideSlots)) :
      ∃ d, Reports d op i.source.source_id p.program.origin.span code ∧ d.message = msg ∧
        Run (Stores a b) out (· = .Ok (.NullWithError d)) := by
    let failure := PowerDiagnostics.numeric p.program.origin.span op code msg
    have exec := ready (.Err failure) emptyWideSlots h
    obtain ⟨d, fields, message, returned⟩ := (ScalarEvaluation.deliverNumeric text projection p i ctx limits take cost polls
      op origin (· = .Err failure) (fun o h => ⟨emptyWideSlots, h.symm ▸ exec⟩)).1 rfl
    exact ⟨d, fields, message, fun _ seen => Result.ok_injective (seen.symm.trans returned),
      fun _ => ⟨_, returned⟩⟩
  have calculated := calculatedFromEmpty text arithmetic storage option (scaleOf p.environment) op a b
    p.program.origin.span reads (NumericBinding.pair binding _ op (some a) (some b)) content
  refine ⟨?_, ?_, ?_⟩
  · intro zero
    obtain ⟨d, fields, _, returned⟩ := report (calculated.1 zero)
    exact ⟨d, fields, returned⟩
  · intro nz fit
    obtain ⟨d, computed, number, held, readsNumber, storedResult⟩ := calculated.2.1 nz fit
    have outcome := ScalarEvaluation.publishKnownNumber text projection p i ctx limits take cost polls op origin
      number held readsNumber
    have send {response} (f : ∀ next, raw = .ok (.Ok (.Number number), next) → out = .ok response) :
        Run (Stores a b) out (· = response) := by
      have checked : Run (Stores a b) raw (fun (v, _) => v = .Ok (.Number number)) :=
        ⟨storedResult.1, fun stores => storedResult.2 (stores d computed)⟩
      apply ScalarEvaluation.runThroughPublication checked reflect
      rintro ⟨v, next⟩ called eq
      cases eq
      exact ⟨response, f next called, rfl⟩
    constructor
    · intro small
      obtain ⟨classified, publish⟩ := outcome.1 small
      exact ⟨number, held, classified, send (fun next called => publish ⟨next, ready _ next called⟩)⟩
    · intro big
      obtain ⟨diagnostic, fields, publish⟩ := outcome.2 big
      exact ⟨diagnostic, fields, send (fun next called => publish ⟨next, ready _ next called⟩)⟩
  · intro nz big
    obtain ⟨d, fields, message, returned⟩ := report (calculated.2.2 nz big)
    exact ⟨d, fields.range message, returned⟩

theorem observed (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) : Checks.observed := by
  intro take lib pos binding arithmetic text projection p i ctx op e l r a b polls x y z
    compiled shape word lhs rhs c₁ c₂ c₃ limits cost
  have take' : ProgramTake := ProgramProof.program_take_of_slots take
  have run := ScalarEvaluation.deliver take' borrowed cloned rangeClone asRef lib pos p i ctx .modulo
    op e l r a b polls x y z compiled shape word lhs rhs c₁ c₂ c₃ limits cost text
  cases admission : twoLimit e l r (ScalarFrames.function .modulo) limits.steps x y z with
  | some d => simpa only [admission] using run
  | none =>
    have cancelled (h : firstReply x y z = true) :
        Program.evaluate_with_context.observed polls p none ctx = .ok (.Err .Cancelled) := by
      simpa only [admission, h] using run
    cases x
    case true => exact cancelled rfl
    case false =>
      cases y
      case true =>
        have eq := cancelled rfl
        exact ⟨fun _ got => Result.ok_injective (got.symm.trans eq), fun _ => ⟨_, eq⟩⟩
      case false =>
        cases z
        case true =>
          have eq := cancelled rfl
          exact ⟨fun _ got => Result.ok_injective (got.symm.trans eq), fun _ => ⟨_, eq⟩⟩
        case false =>
          dsimp only
          intro reads _ storage option content
          have result := completed take' borrowed cloned rangeClone asRef lib pos binding arithmetic text projection
            p i ctx op e l r a b polls false false false compiled shape word lhs rhs c₁ c₂ c₃
            limits cost admission rfl reads storage option content
          refine ⟨fun r h => result.map (fun _ v => congrArg Result.ok (v.1 r h))
            (fun _ d => congrArg Result.ok (d.1 r h)), ?_⟩
          intro returns
          by_cases zero : BoundarySpec.value (stored b) = 0
          · obtain ⟨_, _, rejected⟩ := result.1 zero
            exact rejected.2 returns.2.2
          · let q := BoundarySpec.remainder (BoundarySpec.value (stored a)) (BoundarySpec.value (stored b))
            by_cases fit : Fits 76 q
            · have published := result.2.1 zero fit
              by_cases small : Fits 38 q
              · obtain ⟨_, _, _, accepted⟩ := published.1 small
                exact accepted.2 returns.2.2
              · obtain ⟨_, _, rejected⟩ := published.2 small
                exact rejected.2 returns.2.2
            · obtain ⟨_, _, rejected⟩ := result.2.2 zero fit
              exact rejected.2 returns.2.2

def Checks.observedFromWords : Prop :=
  ProgramProof.SlotsTake →
  Library → ScalarFrames.Positional → NumericBinding.Library → BoundaryDigits.ModuloPremises →
   Text → Projection →
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (op : Str) (e l r : Expr) (a b : Number) (polls : Polls) (x y z : Bool),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (.Regular (.Scalar .Modulo)) (binaryArgs l r) → CallLowering.builtinName (.Regular (.Scalar .Modulo)) = op →
    l.kind = .Number a → r.kind = .Number b →
    polls 0#u32 ctx = .ok x → (x = false → polls 1#u32 ctx = .ok y) →
    (x = false → y = false → polls 2#u32 ctx = .ok z) →
    ∀ limits, limitsOf p.environment = .ok limits →
    let out := Program.evaluate_with_context.observed polls p none ctx
    match twoLimit e l r (ScalarFrames.function .modulo) limits.steps x y z with
    | some d => out = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
    | none =>
      if x then out = .ok (.Err .Cancelled)
      else if y then Run (ConstantReturns p 0) out (· = .Err .Cancelled)
      else if z then Run (ConstantReturns p 0 ∧ ConstantReturns p 1) out (· = .Err .Cancelled)
      else (WideReads ∨ IsNarrow a ∧ IsNarrow b) → (¬ (IsNarrow a ∧ IsNarrow b) → WideCopyValue) →
        Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
        BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
        StoreContent a b →
        Run (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ Stores a b) out (fun result => FullAt op p i a b (.ok result))

theorem observedFromWords (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) : Checks.observedFromWords := by
  intro take lib pos binding kernel text projection p i ctx op e l r a b polls x y z
    compiled shape word lhs rhs c₁ c₂ c₃ limits cost
  have take' : ProgramTake := ProgramProof.program_take_of_slots take
  have run := ScalarEvaluation.deliver take' borrowed cloned rangeClone asRef lib pos p i ctx .modulo
    op e l r a b polls x y z compiled shape word lhs rhs c₁ c₂ c₃ limits cost text
  cases admission : twoLimit e l r (ScalarFrames.function .modulo) limits.steps x y z with
  | some d => simpa only [admission] using run
  | none =>
    have cancelled (h : firstReply x y z = true) :
        Program.evaluate_with_context.observed polls p none ctx = .ok (.Err .Cancelled) := by
      simpa only [admission, h] using run
    cases x
    case true => exact cancelled rfl
    case false =>
      cases y
      case true =>
        have eq := cancelled rfl
        exact ⟨fun _ got => Result.ok_injective (got.symm.trans eq), fun _ => ⟨_, eq⟩⟩
      case false =>
        cases z
        case true =>
          have eq := cancelled rfl
          exact ⟨fun _ got => Result.ok_injective (got.symm.trans eq), fun _ => ⟨_, eq⟩⟩
        case false =>
          dsimp only
          intro reads copied storage option content
          have answer := observed borrowed cloned rangeClone asRef take lib pos binding
            (kernel.contracts storage.classification) text projection p i ctx op e l r a b polls
            false false false compiled shape word lhs rhs c₁ c₂ c₃ limits cost
          rw [admission] at answer
          exact answer reads copied storage option content

private theorem contextFromObservation (observed : Checks.observed) :
    Checks.context := by
  intro take lib pos binding kernel text projection p i ctx reply op e l r a b
    compiled shape word lhs rhs poll limits cost
  have run := observed take lib pos binding kernel text projection p i ctx op e l r a b
    Polls.fixed reply reply reply compiled shape word lhs rhs poll (fun _ => poll) (fun _ _ => poll) limits cost
  cases reply <;> simpa only [fixed_program, Bool.false_eq_true, ↓reduceIte] using run

theorem context (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) : Checks.context :=
  contextFromObservation (observed borrowed cloned rangeClone asRef)

def Checks.contextFromWords : Prop :=
  ProgramProof.SlotsTake →
  Library → ScalarFrames.Positional → NumericBinding.Library → BoundaryDigits.ModuloPremises →
   Text → Projection →
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (reply : Bool)
    (op : Str) (e l r : Expr) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (.Regular (.Scalar .Modulo)) (binaryArgs l r) → CallLowering.builtinName (.Regular (.Scalar .Modulo)) = op →
    l.kind = .Number a → r.kind = .Number b → EvaluationContext.is_cancelled ctx = .ok reply →
    ∀ limits, limitsOf p.environment = .ok limits →
    let out := Program.evaluate_with_context p none ctx
    match twoLimit e l r (ScalarFrames.function .modulo) limits.steps reply reply reply with
    | some d => out = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
    | none =>
      if reply then out = .ok (.Err .Cancelled)
      else (WideReads ∨ IsNarrow a ∧ IsNarrow b) → (¬ (IsNarrow a ∧ IsNarrow b) → WideCopyValue) →
        Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
        BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
        StoreContent a b →
        Run (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ Stores a b) out (fun result => FullAt op p i a b (.ok result))

private theorem contextFromWordObservation (observed : Checks.observedFromWords) :
    Checks.contextFromWords := by
  intro take lib pos binding kernel text projection p i ctx reply op e l r a b
    compiled shape word lhs rhs poll limits cost
  have run := observed take lib pos binding kernel text projection p i ctx op e l r a b
    Polls.fixed reply reply reply compiled shape word lhs rhs poll (fun _ => poll) (fun _ _ => poll) limits cost
  cases reply <;> simpa only [fixed_program, Bool.false_eq_true, ↓reduceIte] using run

theorem contextFromWords (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) : Checks.contextFromWords :=
  contextFromWordObservation (observedFromWords borrowed cloned rangeClone asRef)

theorem basic (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) : Checks.basic := by
  intro take lib pos binding arithmetic text projection unset view heap p i op e l r a b
    compiled shape word lhs rhs limits cost
  have take' : ProgramTake := ProgramProof.program_take_of_slots take
  obtain ⟨ctx, created, _, poll⟩ := fresh unset view heap
  have eq : Program.evaluate p = Program.evaluate_with_context p none ctx := by
    simp only [Program.evaluate, created, Std.bind_ok]
  cases admission : twoLimit e l r (ScalarFrames.function .modulo) limits.steps false false false with
  | some d =>
    have run := context borrowed cloned rangeClone asRef take lib pos binding arithmetic text projection p i ctx false
      op e l r a b compiled shape word lhs rhs poll limits cost
    have full : Program.evaluate p = .ok (.Err (.Diagnostic (mark i.source.source_id d))) := by
      rw [eq]
      simpa only [admission] using run
    exact ⟨full, (value_only p).2.2 _ full⟩
  | none =>
    intro reads  storage option content
    have result := completed take' borrowed cloned rangeClone asRef lib pos binding arithmetic text projection
      p i ctx op e l r a b Polls.fixed false false false compiled shape word lhs rhs poll
      (fun _ => poll) (fun _ _ => poll) limits cost admission rfl reads storage option content
    dsimp only at result
    rw [fixed_program] at result
    rw [← eq] at result
    exact result.map
      (fun n => ScalarEvaluation.projectPublishedRun (fun h => h.2.2) ((value_only p).1 (.Number n)))
      (fun d => ScalarEvaluation.projectPublishedRun (fun h => h.2.2) ((value_only p).2.1 d))

def Checks.basicFromWords : Prop :=
  ProgramProof.SlotsTake →
  Library → ScalarFrames.Positional → NumericBinding.Library → BoundaryDigits.ModuloPremises →
   Text → Projection →
  Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (i : Inputs p) (op : Str) (e l r : Expr) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (.Regular (.Scalar .Modulo)) (binaryArgs l r) → CallLowering.builtinName (.Regular (.Scalar .Modulo)) = op →
    l.kind = .Number a → r.kind = .Number b →
    ∀ limits, limitsOf p.environment = .ok limits →
    match twoLimit e l r (ScalarFrames.function .modulo) limits.steps false false false with
    | some d =>
      Program.evaluate p = .ok (.Err (.Diagnostic (mark i.source.source_id d))) ∧
        Program.evaluate_value p = .ok (.Err (.Runtime (.Diagnostic (mark i.source.source_id d))))
    | none =>
      (WideReads ∨ IsNarrow a ∧ IsNarrow b) →
        Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
        BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
        StoreContent a b →
        BothReturning (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ Stores a b) op p i a b

theorem basicFromWords (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) : Checks.basicFromWords := by
  intro take lib pos binding kernel text projection unset view heap p i op e l r a b
    compiled shape word lhs rhs limits cost
  cases admission : twoLimit e l r (ScalarFrames.function .modulo) limits.steps false false false with
  | some d =>
    obtain ⟨ctx, made, _, checked⟩ := fresh unset view heap
    have run := contextFromWords borrowed cloned rangeClone asRef take lib pos binding kernel text projection
      p i ctx false op e l r a b compiled shape word lhs rhs checked limits cost
    have full : Program.evaluate p = .ok (.Err (.Diagnostic (mark i.source.source_id d))) := by
      simp only [Program.evaluate, made, Std.bind_ok]
      simpa only [admission] using run
    exact ⟨full, (value_only p).2.2 _ full⟩
  | none =>
    intro reads storage option content
    have run := basic borrowed cloned rangeClone asRef take lib pos binding
      (kernel.contracts storage.classification) text projection unset view heap p i op e l r a b
      compiled shape word lhs rhs limits cost
    rw [admission] at run
    exact run reads storage option content

end
end Feelite.ProgramModulo

#print axioms Feelite.ProgramModulo.observed
#print axioms Feelite.ProgramModulo.observedFromWords
#print axioms Feelite.ProgramModulo.context
#print axioms Feelite.ProgramModulo.contextFromWords
#print axioms Feelite.ProgramModulo.basic
#print axioms Feelite.ProgramModulo.basicFromWords
