import CProgramEntry
import PublicClassificationPremises
import BoundaryCallerPremises
import DivisionDelivery
import ScalarPairPublic
import ScalarModulo
import NumericBinding
import ScalarCallBindings

namespace Feelite.ScalarEvaluation

open ProgramExtract.environment (EvaluationLimits)

open Aeneas Aeneas.Std
open BoundarySpec
open DecimalStorage (Fits)
open OperandCall.value (Value)
open PowerBudgetExtract (Polls)
open PowerDiagnostics (Text)
open CallLowering (Library binaryArgs)
open LinearScalarExtract.eval.linear (LinearProgram)
open LinearScalarExtract.eval.source_eval (evaluate)
open ExactOperators (Projection)
open OutcomeCall.«syntax».ast (Expr)
open ProgramExtract
open program (Program)
open evaluation_context (EvaluationContext CancellationSignal)
open ProgramProof
open ScalarFrames (function)
open ScalarDivision (builtin mode pair arguments)
open ProgramDivision (FullAt Both)

noncomputable section

open RestatementView (stored IsNarrow WideReads WideCopyValue WideNewValue StoreReturnsFor SelectsNarrow toFixed Run)


def Admitted (p : Program) (op : Str) (a b : Number) : Prop :=
  (scaleOf p.environment).val ≤ 38 ∧
    arguments p.program.origin.span op (pair (.Number a) (.Number b)) = .ok (.Ok ())

noncomputable def divisionKernel (f : ScalarDivision.Function)
    (p : Program) (a b : Number) := do
  let x ← feelite.number.Number.exact_operand_ref a
  let y ← feelite.number.Number.exact_operand_ref b
  feelite.feelite_decnum.fixed_division.wide.divide_fixed x y
    (match f with
      | .div => .Exact
      | .divround => .HalfEven (scaleOf p.environment))

def DivisionStorage (f : ScalarDivision.Function) (p : Program) (a b : Number) : Prop :=
  ∀ d, divisionKernel f p a b = .ok (.Ok d) →
    let choice := match d with
      | .Narrow n => feelite.number.decimal_text.stored_narrow_number n
      | .Wide v => feelite.number.decimal_text.stored_number v
    SelectsNarrow (toFixed d) ∨ ∀ w, choice = .ok (some (.Wide w)) → StoreReturnsFor w

def DivisionContents (f : ScalarDivision.Function) (p : Program) (a b : Number) : Prop :=
  ∀ d, divisionKernel f p a b = .ok (.Ok d) → ¬ SelectsNarrow (toFixed d) → WideNewValue ∧ WideCopyValue ∧ WideReads

def DivisionBoth (returns : Prop) (op : Str) (f : ScalarDivision.Function) (p : Program)
    (i : Inputs p) (a b : Number) : Prop :=
  ProgramDivision.ResultAt op i.source.source_id p.program.origin.span (mode f (scaleOf p.environment)) a b
    (fun n => Run returns (Program.evaluate p) (· = .Ok (.Value (.Number n))) ∧
      Run returns (Program.evaluate_value p) (· = .Ok (.Number n)))
    (fun d => Run returns (Program.evaluate p) (· = .Ok (.NullWithError d)) ∧
      Run returns (Program.evaluate_value p) (· = .Err (.Diagnostic d)))

section

open Aeneas Aeneas.Std BoundarySpec DecimalStorage
open RestatementView (stored IsNarrow WideReads WideNewValue WideCopyValue StoreReturnsFor SelectsNarrow toFixed Run)
open ProgramProof
open ScalarDivision (pair arguments)
open feelite.feelite_decnum (DecimalScale)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimal)
open OperandCall.value (Value)
open PowerDiagnostics (Text numeric overflow)
open private unfolded bind_division from BoundaryDivisionProof

private theorem requiredQuotient (contracts : feelite.Feelite.DivisionCorePremises.Contracts)
    (search : BoundaryFinalStatementTypes.OperandSearch) (a b : Number) (k : DivisionKind)
    (reads : WideReads ∨ IsNarrow a ∧ IsNarrow b) (dom : feelite.Feelite.DivisionSpec.InDomain k)
    {d : ExactDecimal} (computed : BinaryArithmetic.divisionKernel k a b = .ok (.Ok d))
    {q : ℚ} (quotient : Quotient k (value (stored a) / value (stored b)) q) :
    PublicClassificationSpec.valueOf (toFixed d) = q := by
  have left := BoundaryFinalStatementTypes.operand_of_search search a
    (fun wide => reads.resolve_right (fun narrow => wide narrow.1))
  have right := BoundaryFinalStatementTypes.operand_of_search search b
    (fun wide => reads.resolve_right (fun narrow => wide narrow.2))
  obtain ⟨result, evaluated, overflowed, checked⟩ :=
    feelite.Feelite.DivisionProof.checked_all contracts (stored a).1 (stored b).1 k dom
  have actual : BinaryArithmetic.divisionKernel k a b = .ok result := by
    unfold BinaryArithmetic.divisionKernel
    rw [left, right]
    exact evaluated
  have same := Result.ok_injective (actual.symm.trans computed)
  subst result
  have noOverflow : ¬ feelite.Feelite.DivisionProof.outsideRoundingRange k
      (feelite.Feelite.DivisionSpec.exactValue (stored a).1 / feelite.Feelite.DivisionSpec.exactValue (stored b).1) := by
    intro tooLarge
    have impossible := overflowed tooLarge
    cases impossible
  obtain ⟨_, _, valueRequired⟩ := checked noOverflow
  unfold feelite.Feelite.DivisionSpec.HasRequiredValue at valueRequired
  rw [show feelite.Feelite.DivisionSpec.toFixed d = toFixed d by cases d <;> rfl,
    BoundaryDivisionProof.value_eq, BoundaryDivisionProof.value_eq, BoundaryDivisionProof.value_eq] at valueRequired
  exact valueRequired.trans ((BoundaryDivisionProof.quotient_iff _ _ _).1 quotient).2.symm

private theorem evaluationStores (f : ScalarDivision.Function) (s : DecimalScale) (span : Span)
    (op : Str) (a b : Number) (d : ExactDecimal)
    (admitted : arguments span op (pair (.Number a) (.Number b)) = .ok (.Ok ()))
    (computed : BinaryArithmetic.divisionKernel (mode f s) a b = .ok (.Ok d)) :
    ScalarExtract.eval.builtin_scalar.evaluate emptyWideSlots s (builtin f) op
      (pair (.Number a) (.Number b)) span =
      OperatorOperands.wrap (feelite.eval.numeric.store_exact emptyWideSlots span op d) := by
  have called := ScalarDivision.dispatch emptyWideSlots f s op (some a) (some b) span
  unfold arguments at admitted
  simp only [OperatorOperands.inject, admitted, Std.bind_ok] at called
  rw [called, unfolded, bind_division computed]

private theorem calculatedFromEmpty (text : Text) (arithmetic : feelite.Feelite.DivisionCorePremises.Contracts)
    (storage : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True)
    (option : NumberStorageSpec.StoreExactPremises)
    (f : ScalarDivision.Function) (p : Program) (op : Str) (a b : Number)
    (reads : WideReads ∨ IsNarrow a ∧ IsNarrow b) (admitted : Admitted p op a b)
    (content : DivisionContents f p a b) :
    let s := scaleOf p.environment
    let span := p.program.origin.span
    let k := mode f s
    let q := value (stored a) / value (stored b)
    let evaluation := ScalarExtract.eval.builtin_scalar.evaluate emptyWideSlots s (builtin f) op
      (pair (.Number a) (.Number b)) span
    (value (stored b) = 0 → evaluation = .ok (.Err (numeric span op (toStr "DIVISION_BY_ZERO")
      (toStr "a zero divisor has no quotient")), emptyWideSlots)) ∧
    (value (stored b) ≠ 0 → k = .Exact → ¬ Terminating q →
      evaluation = .ok (.Err (numeric span op (toStr "INVALID_NUMBER")
        (toStr "the numeric operation has no valid decimal result")), emptyWideSlots)) ∧
    (value (stored b) ≠ 0 → (k = .Exact → Terminating q) →
      ∃ r, Quotient k q r ∧
        (BoundaryDivisionProof.fitsQuotient k q r →
          ∃ d, divisionKernel f p a b = .ok (.Ok d) ∧ ∃ n, Holds (stored n) r ∧ (WideReads ∨ IsNarrow n) ∧
            Run (DivisionStorage f p a b) evaluation (fun (v, _) => v = .Ok (.Number n))) ∧
        (¬ BoundaryDivisionProof.fitsQuotient k q r →
          evaluation = .ok (.Err (overflow span op), emptyWideSlots))) := by
  have search := storage.classification.search
  have checked := ScalarDivision.division text arithmetic search storage emptyWideSlots f (scaleOf p.environment)
    op a b p.program.origin.span reads admitted.1 admitted.2
  simp only [BoundaryFinalStatementTypes.storage_value_eq] at checked
  refine ⟨checked.1, checked.2.1, ?_⟩
  intro nz finite
  obtain ⟨r, quotient, fits, beyond⟩ := checked.2.2 nz finite (fun _ => option)
  refine ⟨r, quotient, ?_, beyond⟩
  intro within
  obtain ⟨d, computed, _⟩ := fits within
  have kernel : divisionKernel f p a b = .ok (.Ok d) := by
    cases f <;> exact computed
  have domain : feelite.Feelite.DivisionSpec.InDomain (mode f (scaleOf p.environment)) := by
    cases f <;> first | exact admitted.1 | trivial
  have valueEq := requiredQuotient arithmetic search a b (mode f (scaleOf p.environment))
    reads domain computed quotient
  have fit : Fits 76 (RestatementView.value (toFixed d)) := by
    rw [BoundaryFinalStatementTypes.storage_value_eq, valueEq]
    exact within.1
  obtain ⟨n, held, narrowN, storedValue⟩ := storeExactFromEmpty option storage p.program.origin.span
    op d fit (fun wide => (content d kernel wide).1)
  refine ⟨d, kernel, n, valueEq ▸ held, ?_, ?_⟩
  · by_cases narrow : SelectsNarrow (toFixed d)
    · exact Or.inr (narrowN narrow)
    · exact Or.inl (content d kernel narrow).2.2
  · rw [evaluationStores f (scaleOf p.environment) p.program.origin.span op a b d admitted.2 computed]
    exact ⟨storedValue.1, fun returns => storedValue.2 (returns d kernel)⟩

end

private theorem mapResultAt {op : Str} {id : Label} {span : Span} {k : DivisionKind} {a b : Number}
    {accept accept' : Number → Prop} {reject reject' : feelite.diagnostic.Diagnostic → Prop}
    (reported : ProgramDivision.ResultAt op id span k a b accept reject)
    (success : ∀ n, accept n → accept' n) (failure : ∀ d, reject d → reject' d) :
    ProgramDivision.ResultAt op id span k a b accept' reject' := by
  have diagnostic {P : feelite.diagnostic.Diagnostic → Prop} (h : ∃ d, P d ∧ reject d) : ∃ d, P d ∧ reject' d := by
    obtain ⟨d, fields, result⟩ := h
    exact ⟨d, fields, failure d result⟩
  refine ⟨fun zero => diagnostic (reported.1 zero), fun nz exactMode infinite =>
    diagnostic (reported.2.1 nz exactMode infinite), ?_⟩
  intro nz finite
  obtain ⟨q, quotient, fits, beyond⟩ := reported.2.2 nz finite
  refine ⟨q, quotient, ?_, fun big => diagnostic (beyond big)⟩
  intro fit
  refine ⟨?_, fun big => diagnostic ((fits fit).2 big)⟩
  intro small
  obtain ⟨n, held, classified, out⟩ := (fits fit).1 small
  exact ⟨n, held, classified, success n out⟩

private theorem completed (take : ProgramTake)
    (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone)
    (lib : Library) (pos : ScalarFrames.Positional) (arithmetic : feelite.Feelite.DivisionCorePremises.Contracts)
    (text : Text) (projection : Projection) (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (f : ScalarDivision.Function) (op : Str) (e l r : Expr) (a b : Number) (polls : Polls) (x y z : Bool)
    (compiled : LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program)
    (shape : e.kind = .Builtin (function (.divide f)) (binaryArgs l r))
    (word : CallLowering.builtinName (function (.divide f)) = op) (lhs : l.kind = .Number a) (rhs : r.kind = .Number b)
    (c₁ : polls 0#u32 ctx = .ok x) (c₂ : x = false → polls 1#u32 ctx = .ok y)
    (c₃ : x = false → y = false → polls 2#u32 ctx = .ok z)
    (limits : EvaluationLimits) (cost : limitsOf p.environment = .ok limits)
    (admission : twoLimit e l r (function (.divide f)) limits.steps x y z = none)
    (running : firstReply x y z = false) (admitted : Admitted p op a b)
    (reads : WideReads ∨ IsNarrow a ∧ IsNarrow b)
    (storage : Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True)
    (option : BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse)
    (content : DivisionContents f p a b) :
    let out := Program.evaluate_with_context.observed polls p none ctx
    ProgramDivision.ResultAt op i.source.source_id p.program.origin.span (mode f (scaleOf p.environment)) a b
      (fun n => Run (DivisionStorage f p a b) out (· = .Ok (.Value (.Number n))))
      (fun d => Run (DivisionStorage f p a b) out (· = .Ok (.NullWithError d))) := by
  let out := Program.evaluate_with_context.observed polls p none ctx
  let raw := ScalarExtract.eval.builtin_scalar.evaluate emptyWideSlots (scaleOf p.environment)
    (builtin f) op (pair (.Number a) (.Number b)) p.program.origin.span
  have delivery := deliver take borrowed cloned rangeClone asRef lib pos p i ctx (.divide f)
    op e l r a b polls x y z compiled shape word lhs rhs c₁ c₂ c₃ limits cost text
  rw [admission, running] at delivery
  obtain ⟨origin, ready⟩ := delivery
  have reflect := scalarPairReturned take borrowed cloned rangeClone asRef lib pos p i ctx (builtin f)
    e l r op a b polls x y z compiled shape word lhs rhs c₁ c₂ c₃ limits cost admission running
  have report {code msg : Str}
      (h : raw = .ok (.Err (PowerDiagnostics.numeric p.program.origin.span op code msg), emptyWideSlots)) :
      ∃ d, Reports d op i.source.source_id p.program.origin.span code ∧ d.message = msg ∧
        Run (DivisionStorage f p a b) out (· = .Ok (.NullWithError d)) := by
    let failure := PowerDiagnostics.numeric p.program.origin.span op code msg
    have exec := ready (.Err failure) emptyWideSlots h
    obtain ⟨d, fields, message, returned⟩ := (deliverNumeric text projection p i ctx limits take cost polls
      op origin (· = .Err failure) (fun o h => ⟨emptyWideSlots, h.symm ▸ exec⟩)).1 rfl
    exact ⟨d, fields, message, fun _ seen => Result.ok_injective (seen.symm.trans returned),
      fun _ => ⟨_, returned⟩⟩
  have calculated := calculatedFromEmpty text arithmetic storage option f p op a b reads admitted content
  refine ⟨?_, ?_, ?_⟩
  · intro zero
    obtain ⟨d, fields, _, returned⟩ := report (calculated.1 zero)
    exact ⟨d, fields, returned⟩
  · intro nz exactMode infinite
    obtain ⟨d, fields, _, returned⟩ := report (calculated.2.1 nz exactMode infinite)
    exact ⟨d, fields, returned⟩
  · intro nz finite
    obtain ⟨r, quotient, fits, beyond⟩ := calculated.2.2 nz finite
    refine ⟨r, quotient, ?_, ?_⟩
    · intro fit
      obtain ⟨_, _, number, held, readsNumber, storedResult⟩ := fits fit
      have outcome := publishKnownNumber text projection p i ctx limits take cost polls op origin number held readsNumber
      have send {response} (finish : ∀ next, raw = .ok (.Ok (.Number number), next) → out = .ok response) :
          Run (DivisionStorage f p a b) out (· = response) := by
        apply runThroughPublication storedResult reflect
        rintro ⟨v, next⟩ called eq
        cases eq
        exact ⟨response, finish next called, rfl⟩
      constructor
      · intro small
        obtain ⟨classified, publish⟩ := outcome.1 small
        exact ⟨number, held, classified, send (fun next called => publish ⟨next, ready _ next called⟩)⟩
      · intro big
        obtain ⟨diagnostic, fields, publish⟩ := outcome.2 big
        exact ⟨diagnostic, fields, send (fun next called => publish ⟨next, ready _ next called⟩)⟩
    · intro big
      obtain ⟨d, fields, message, returned⟩ := report (beyond big)
      exact ⟨d, fields.range message, returned⟩

private theorem observedWith (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone)
    (arithmetic : DecimalClassificationProved.Calls → feelite.Feelite.DivisionCorePremises.Contracts) :
  Library → ScalarFrames.Positional → ProgramProof.SlotsTake →
  Text → Projection →
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (f : ScalarDivision.Function)
    (op : Str) (e l r : Expr) (a b : Number) (polls : Polls) (x y z : Bool),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (function (.divide f)) (binaryArgs l r) → CallLowering.builtinName (function (.divide f)) = op →
    l.kind = .Number a → r.kind = .Number b →
    polls 0#u32 ctx = .ok x → (x = false → polls 1#u32 ctx = .ok y) →
    (x = false → y = false → polls 2#u32 ctx = .ok z) →
    (firstReply x y z = false → Admitted p op a b) →
    ∀ limits, limitsOf p.environment = .ok limits →
    let out := Program.evaluate_with_context.observed polls p none ctx
    match twoLimit e l r (function (.divide f)) limits.steps x y z with
    | some d => out = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
    | none =>
      if x then out = .ok (.Err .Cancelled)
      else if y then Run (ConstantReturns p 0) out (· = .Err .Cancelled)
      else if z then Run (ConstantReturns p 0 ∧ ConstantReturns p 1) out (· = .Err .Cancelled)
      else (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
        (¬ (IsNarrow a ∧ IsNarrow b) → WideCopyValue) →
        Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
        BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
        DivisionContents f p a b →
        Run (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ DivisionStorage f p a b)
          out (fun r => FullAt op (mode f (scaleOf p.environment)) p i a b (.ok r)) := by
  intro lib pos take text projection p i ctx f op e l r a b polls x y z
    compiled shape word lhs rhs c₁ c₂ c₃ admits limits cost
  have take' : ProgramTake := ProgramProof.program_take_of_slots take
  have run := deliver take' borrowed cloned rangeClone asRef lib pos p i ctx (.divide f)
    op e l r a b polls x y z compiled shape word lhs rhs c₁ c₂ c₃ limits cost text
  cases admission : twoLimit e l r (function (.divide f)) limits.steps x y z with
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
          have result := completed take' borrowed cloned rangeClone asRef lib pos (arithmetic storage.classification) text projection
            p i ctx f op e l r a b polls false false false compiled shape word lhs rhs c₁ c₂ c₃
            limits cost admission rfl (admits rfl) (reads.elim Or.inr Or.inl) storage option content
          refine ⟨fun r h => mapResultAt result (fun _ v => congrArg Result.ok (v.1 r h))
            (fun _ d => congrArg Result.ok (d.1 r h)), ?_⟩
          intro returns
          by_cases zero : value (stored b) = 0
          · obtain ⟨_, _, rejected⟩ := result.1 zero
            exact rejected.2 returns.2.2
          · let q := value (stored a) / value (stored b)
            let k := mode f (scaleOf p.environment)
            by_cases finite : k = .Exact → Terminating q
            · obtain ⟨r, _, within, outside⟩ := result.2.2 zero finite
              by_cases fit : BoundaryDivisionProof.fitsQuotient k q r
              · by_cases small : Fits 38 r
                · obtain ⟨_, _, _, accepted⟩ := (within fit).1 small
                  exact accepted.2 returns.2.2
                · obtain ⟨_, _, rejected⟩ := (within fit).2 small
                  exact rejected.2 returns.2.2
              · obtain ⟨_, _, rejected⟩ := outside fit
                exact rejected.2 returns.2.2
            · have exactMode : k = .Exact := by
                by_contra other
                exact finite (fun h => (other h).elim)
              have infinite : ¬ Terminating q := fun h => finite (fun _ => h)
              obtain ⟨_, _, rejected⟩ := result.2.1 zero exactMode infinite
              exact rejected.2 returns.2.2

def Checks.observedFromWords : Prop :=
  Library → ScalarFrames.Positional → BoundaryDigits.DivisionPremises →
  ProgramProof.SlotsTake →
  Text → Projection →
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (f : ScalarDivision.Function)
    (op : Str) (e l r : Expr) (a b : Number) (polls : Polls) (x y z : Bool),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (function (.divide f)) (binaryArgs l r) → CallLowering.builtinName (function (.divide f)) = op →
    l.kind = .Number a → r.kind = .Number b →
    polls 0#u32 ctx = .ok x → (x = false → polls 1#u32 ctx = .ok y) →
    (x = false → y = false → polls 2#u32 ctx = .ok z) →
    (firstReply x y z = false → Admitted p op a b) →
    ∀ limits, limitsOf p.environment = .ok limits →
    let out := Program.evaluate_with_context.observed polls p none ctx
    match twoLimit e l r (function (.divide f)) limits.steps x y z with
    | some d => out = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
    | none =>
      if x then out = .ok (.Err .Cancelled)
      else if y then Run (ConstantReturns p 0) out (· = .Err .Cancelled)
      else if z then Run (ConstantReturns p 0 ∧ ConstantReturns p 1) out (· = .Err .Cancelled)
      else (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
        (¬ (IsNarrow a ∧ IsNarrow b) → WideCopyValue) →
        Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
        BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
        DivisionContents f p a b →
        Run (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ DivisionStorage f p a b)
          out (fun r => FullAt op (mode f (scaleOf p.environment)) p i a b (.ok r))

def Checks.observed : Prop :=
  Library → ScalarFrames.Positional → feelite.Feelite.DivisionCorePremises.Contracts →
  ProgramProof.SlotsTake →
  Text → Projection →
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (f : ScalarDivision.Function)
    (op : Str) (e l r : Expr) (a b : Number) (polls : Polls) (x y z : Bool),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (function (.divide f)) (binaryArgs l r) → CallLowering.builtinName (function (.divide f)) = op →
    l.kind = .Number a → r.kind = .Number b →
    polls 0#u32 ctx = .ok x → (x = false → polls 1#u32 ctx = .ok y) →
    (x = false → y = false → polls 2#u32 ctx = .ok z) →
    (firstReply x y z = false → Admitted p op a b) →
    ∀ limits, limitsOf p.environment = .ok limits →
    let out := Program.evaluate_with_context.observed polls p none ctx
    match twoLimit e l r (function (.divide f)) limits.steps x y z with
    | some d => out = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
    | none =>
      if x then out = .ok (.Err .Cancelled)
      else if y then Run (ConstantReturns p 0) out (· = .Err .Cancelled)
      else if z then Run (ConstantReturns p 0 ∧ ConstantReturns p 1) out (· = .Err .Cancelled)
      else (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
        (¬ (IsNarrow a ∧ IsNarrow b) → WideCopyValue) →
        Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
        BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
        DivisionContents f p a b →
        Run (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ DivisionStorage f p a b)
          out (fun r => FullAt op (mode f (scaleOf p.environment)) p i a b (.ok r))

theorem observed (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) :
    Checks.observed := by
  intro lib pos arithmetic
  exact observedWith borrowed cloned rangeClone asRef (fun _ => arithmetic) lib pos

theorem observedFromWords (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) :
    Checks.observedFromWords := by
  intro lib pos kernel
  exact observedWith borrowed cloned rangeClone asRef
    (fun digits => kernel.contracts digits.iteratorCmp digits.referenceOrd digits.search digits.bitWidth) lib pos

private theorem contextWith (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone)
    (arithmetic : DecimalClassificationProved.Calls → feelite.Feelite.DivisionCorePremises.Contracts) :
  Library → ScalarFrames.Positional → ProgramProof.SlotsTake →
  Text → Projection →
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (reply : Bool) (f : ScalarDivision.Function)
    (op : Str) (e l r : Expr) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (function (.divide f)) (binaryArgs l r) → CallLowering.builtinName (function (.divide f)) = op →
    l.kind = .Number a → r.kind = .Number b → EvaluationContext.is_cancelled ctx = .ok reply →
    (reply = false → Admitted p op a b) →
    ∀ limits, limitsOf p.environment = .ok limits →
    let out := Program.evaluate_with_context p none ctx
    match twoLimit e l r (function (.divide f)) limits.steps reply reply reply with
    | some d => out = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
    | none =>
      if reply then out = .ok (.Err .Cancelled)
      else (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
        (¬ (IsNarrow a ∧ IsNarrow b) → WideCopyValue) →
        Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
        BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
        DivisionContents f p a b →
        Run (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ DivisionStorage f p a b)
          out (fun r => FullAt op (mode f (scaleOf p.environment)) p i a b (.ok r)) := by
  intro lib pos take text projection p i ctx reply f op e l r a b
    compiled shape word lhs rhs poll admitted limits cost
  have same : firstReply reply reply reply = reply := by cases reply <;> rfl
  have run := observedWith borrowed cloned rangeClone asRef arithmetic lib pos take text projection p i ctx f op e l r a b
    Polls.fixed reply reply reply compiled shape word lhs rhs poll (fun _ => poll) (fun _ _ => poll)
    (fun ok => admitted (same.symm.trans ok)) limits cost
  cases reply <;> simpa only [fixed_program, Bool.false_eq_true, ↓reduceIte] using run

def Checks.contextFromWords : Prop :=
  Library → ScalarFrames.Positional → BoundaryDigits.DivisionPremises →
  ProgramProof.SlotsTake →
  Text → Projection →
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (reply : Bool) (f : ScalarDivision.Function)
    (op : Str) (e l r : Expr) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (function (.divide f)) (binaryArgs l r) → CallLowering.builtinName (function (.divide f)) = op →
    l.kind = .Number a → r.kind = .Number b → EvaluationContext.is_cancelled ctx = .ok reply →
    (reply = false → Admitted p op a b) →
    ∀ limits, limitsOf p.environment = .ok limits →
    let out := Program.evaluate_with_context p none ctx
    match twoLimit e l r (function (.divide f)) limits.steps reply reply reply with
    | some d => out = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
    | none =>
      if reply then out = .ok (.Err .Cancelled)
      else (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
        (¬ (IsNarrow a ∧ IsNarrow b) → WideCopyValue) →
        Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
        BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
        DivisionContents f p a b →
        Run (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ DivisionStorage f p a b)
          out (fun r => FullAt op (mode f (scaleOf p.environment)) p i a b (.ok r))

def Checks.context : Prop :=
  Library → ScalarFrames.Positional → feelite.Feelite.DivisionCorePremises.Contracts →
  ProgramProof.SlotsTake →
  Text → Projection →
  ∀ (p : Program) (i : Inputs p) (ctx : EvaluationContext) (reply : Bool) (f : ScalarDivision.Function)
    (op : Str) (e l r : Expr) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (function (.divide f)) (binaryArgs l r) → CallLowering.builtinName (function (.divide f)) = op →
    l.kind = .Number a → r.kind = .Number b → EvaluationContext.is_cancelled ctx = .ok reply →
    (reply = false → Admitted p op a b) →
    ∀ limits, limitsOf p.environment = .ok limits →
    let out := Program.evaluate_with_context p none ctx
    match twoLimit e l r (function (.divide f)) limits.steps reply reply reply with
    | some d => out = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
    | none =>
      if reply then out = .ok (.Err .Cancelled)
      else (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
        (¬ (IsNarrow a ∧ IsNarrow b) → WideCopyValue) →
        Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
        BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
        DivisionContents f p a b →
        Run (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ DivisionStorage f p a b)
          out (fun r => FullAt op (mode f (scaleOf p.environment)) p i a b (.ok r))

theorem context (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) :
    Checks.context := by
  intro lib pos arithmetic
  exact contextWith borrowed cloned rangeClone asRef (fun _ => arithmetic) lib pos

theorem contextFromWords (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) :
    Checks.contextFromWords := by
  intro lib pos kernel
  exact contextWith borrowed cloned rangeClone asRef
    (fun digits => kernel.contracts digits.iteratorCmp digits.referenceOrd digits.search digits.bitWidth) lib pos

private theorem basicWith (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone)
    (arithmetic : DecimalClassificationProved.Calls → feelite.Feelite.DivisionCorePremises.Contracts) :
  Library → ScalarFrames.Positional → ProgramProof.SlotsTake →
  Text → Projection →
  Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (i : Inputs p) (f : ScalarDivision.Function) (op : Str) (e l r : Expr) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (function (.divide f)) (binaryArgs l r) → CallLowering.builtinName (function (.divide f)) = op →
    l.kind = .Number a → r.kind = .Number b → Admitted p op a b →
    ∀ limits, limitsOf p.environment = .ok limits →
    match twoLimit e l r (function (.divide f)) limits.steps false false false with
    | some d =>
      Program.evaluate p = .ok (.Err (.Diagnostic (mark i.source.source_id d))) ∧
        Program.evaluate_value p = .ok (.Err (.Runtime (.Diagnostic (mark i.source.source_id d))))
    | none =>
      (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
      (¬ (IsNarrow a ∧ IsNarrow b) → WideCopyValue) →
      Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
      BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
      DivisionContents f p a b →
      DivisionBoth (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ DivisionStorage f p a b)
        op f p i a b := by
  intro lib pos take text projection unset view heap p i f op e l r a b
    compiled shape word lhs rhs admits limits cost
  have take' : ProgramTake := ProgramProof.program_take_of_slots take
  obtain ⟨ctx, created, _, poll⟩ := fresh unset view heap
  have eq : Program.evaluate p = Program.evaluate_with_context p none ctx := by
    simp only [Program.evaluate, created, Std.bind_ok]
  cases admission : twoLimit e l r (function (.divide f)) limits.steps false false false with
  | some d =>
    have run := contextWith borrowed cloned rangeClone asRef arithmetic lib pos take text projection p i ctx false
      f op e l r a b compiled shape word lhs rhs poll (fun _ => admits) limits cost
    have full : Program.evaluate p = .ok (.Err (.Diagnostic (mark i.source.source_id d))) := by
      rw [eq]
      simpa only [admission] using run
    exact ⟨full, (value_only p).2.2 _ full⟩
  | none =>
    intro reads _ storage option content
    have result := completed take' borrowed cloned rangeClone asRef lib pos (arithmetic storage.classification) text projection
      p i ctx f op e l r a b Polls.fixed false false false compiled shape word lhs rhs poll
      (fun _ => poll) (fun _ _ => poll) limits cost admission rfl admits (reads.elim Or.inr Or.inl) storage option content
    dsimp only at result
    rw [fixed_program] at result
    rw [← eq] at result
    exact mapResultAt result (fun n => projectPublishedRun (fun h => h.2.2) ((value_only p).1 (.Number n)))
      (fun d => projectPublishedRun (fun h => h.2.2) ((value_only p).2.1 d))

def Checks.basicFromWords : Prop :=
  Library → ScalarFrames.Positional → BoundaryDigits.DivisionPremises →
  ProgramProof.SlotsTake →
  Text → Projection →
  Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (i : Inputs p) (f : ScalarDivision.Function) (op : Str) (e l r : Expr) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (function (.divide f)) (binaryArgs l r) → CallLowering.builtinName (function (.divide f)) = op →
    l.kind = .Number a → r.kind = .Number b → Admitted p op a b →
    ∀ limits, limitsOf p.environment = .ok limits →
    match twoLimit e l r (function (.divide f)) limits.steps false false false with
    | some d =>
      Program.evaluate p = .ok (.Err (.Diagnostic (mark i.source.source_id d))) ∧
        Program.evaluate_value p = .ok (.Err (.Runtime (.Diagnostic (mark i.source.source_id d))))
    | none =>
      (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
      (¬ (IsNarrow a ∧ IsNarrow b) → WideCopyValue) →
      Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
      BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
      DivisionContents f p a b →
      DivisionBoth (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ DivisionStorage f p a b)
        op f p i a b

def Checks.basic : Prop :=
  Library → ScalarFrames.Positional → feelite.Feelite.DivisionCorePremises.Contracts →
  ProgramProof.SlotsTake →
  Text → Projection →
  Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (i : Inputs p) (f : ScalarDivision.Function) (op : Str) (e l r : Expr) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (function (.divide f)) (binaryArgs l r) → CallLowering.builtinName (function (.divide f)) = op →
    l.kind = .Number a → r.kind = .Number b → Admitted p op a b →
    ∀ limits, limitsOf p.environment = .ok limits →
    match twoLimit e l r (function (.divide f)) limits.steps false false false with
    | some d =>
      Program.evaluate p = .ok (.Err (.Diagnostic (mark i.source.source_id d))) ∧
        Program.evaluate_value p = .ok (.Err (.Runtime (.Diagnostic (mark i.source.source_id d))))
    | none =>
      (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
      (¬ (IsNarrow a ∧ IsNarrow b) → WideCopyValue) →
      Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
      BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
      DivisionContents f p a b →
      DivisionBoth (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ DivisionStorage f p a b)
        op f p i a b

theorem basic (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) :
    Checks.basic := by
  intro lib pos arithmetic
  exact basicWith borrowed cloned rangeClone asRef (fun _ => arithmetic) lib pos

theorem basicFromWords (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) :
    Checks.basicFromWords := by
  intro lib pos kernel
  exact basicWith borrowed cloned rangeClone asRef
    (fun digits => kernel.contracts digits.iteratorCmp digits.referenceOrd digits.search digits.bitWidth) lib pos

def Checks.admission : Prop :=
  NumericBinding.Library → ∀ (p : Program) (op : Str) (a b : Number),
    (scaleOf p.environment).val ≤ 38 → Admitted p op a b

theorem admission : Checks.admission := by
  intro binding p op a b scale
  exact ⟨scale, NumericBinding.pair binding p.program.origin.span op (some a) (some b)⟩

private theorem boundWith (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone)
    (arithmetic : DecimalClassificationProved.Calls → feelite.Feelite.DivisionCorePremises.Contracts) :
  NumericBinding.Library → Library → ScalarFrames.Positional → ProgramProof.SlotsTake →
  Text → Projection →
  Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (i : Inputs p) (f : ScalarDivision.Function) (op : Str) (e l r : Expr) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (function (.divide f)) (binaryArgs l r) → CallLowering.builtinName (function (.divide f)) = op →
    l.kind = .Number a → r.kind = .Number b → (scaleOf p.environment).val ≤ 38 →
    ∀ limits, limitsOf p.environment = .ok limits →
    match twoLimit e l r (function (.divide f)) limits.steps false false false with
    | some d =>
      Program.evaluate p = .ok (.Err (.Diagnostic (mark i.source.source_id d))) ∧
        Program.evaluate_value p = .ok (.Err (.Runtime (.Diagnostic (mark i.source.source_id d))))
    | none =>
      (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
      (¬ (IsNarrow a ∧ IsNarrow b) → WideCopyValue) →
      Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
      BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
      DivisionContents f p a b →
      DivisionBoth (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ DivisionStorage f p a b)
        op f p i a b := by
  intro binding lib pos take text projection unset view heap p i f op e l r a b
    compiled shape word lhs rhs scale
  exact basicWith borrowed cloned rangeClone asRef arithmetic lib pos take text projection unset view heap p i f op e l r a b
    compiled shape word lhs rhs ⟨scale, NumericBinding.pair binding p.program.origin.span op (some a) (some b)⟩

def Checks.boundFromWords : Prop :=
  NumericBinding.Library → Library → ScalarFrames.Positional → BoundaryDigits.DivisionPremises →
  ProgramProof.SlotsTake →
  Text → Projection →
  Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (i : Inputs p) (f : ScalarDivision.Function) (op : Str) (e l r : Expr) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (function (.divide f)) (binaryArgs l r) → CallLowering.builtinName (function (.divide f)) = op →
    l.kind = .Number a → r.kind = .Number b → (scaleOf p.environment).val ≤ 38 →
    ∀ limits, limitsOf p.environment = .ok limits →
    match twoLimit e l r (function (.divide f)) limits.steps false false false with
    | some d =>
      Program.evaluate p = .ok (.Err (.Diagnostic (mark i.source.source_id d))) ∧
        Program.evaluate_value p = .ok (.Err (.Runtime (.Diagnostic (mark i.source.source_id d))))
    | none =>
      (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
      (¬ (IsNarrow a ∧ IsNarrow b) → WideCopyValue) →
      Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
      BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
      DivisionContents f p a b →
      DivisionBoth (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ DivisionStorage f p a b)
        op f p i a b

def Checks.bound : Prop :=
  NumericBinding.Library → Library → ScalarFrames.Positional → feelite.Feelite.DivisionCorePremises.Contracts →
  ProgramProof.SlotsTake →
  Text → Projection →
  Unset → Viewed (none : Option CancellationSignal) → (∃ a, DefaultStorage = .ok a) →
  ∀ (p : Program) (i : Inputs p) (f : ScalarDivision.Function) (op : Str) (e l r : Expr) (a b : Number),
    LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Builtin (function (.divide f)) (binaryArgs l r) → CallLowering.builtinName (function (.divide f)) = op →
    l.kind = .Number a → r.kind = .Number b → (scaleOf p.environment).val ≤ 38 →
    ∀ limits, limitsOf p.environment = .ok limits →
    match twoLimit e l r (function (.divide f)) limits.steps false false false with
    | some d =>
      Program.evaluate p = .ok (.Err (.Diagnostic (mark i.source.source_id d))) ∧
        Program.evaluate_value p = .ok (.Err (.Runtime (.Diagnostic (mark i.source.source_id d))))
    | none =>
      (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
      (¬ (IsNarrow a ∧ IsNarrow b) → WideCopyValue) →
      Feelite.PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True →
      BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
      DivisionContents f p a b →
      DivisionBoth (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ DivisionStorage f p a b)
        op f p i a b

theorem bound (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) :
    Checks.bound := by
  intro binding lib pos arithmetic
  exact boundWith borrowed cloned rangeClone asRef (fun _ => arithmetic) binding lib pos

theorem boundFromWords (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) :
    Checks.boundFromWords := by
  intro binding lib pos kernel
  exact boundWith borrowed cloned rangeClone asRef
    (fun digits => kernel.contracts digits.iteratorCmp digits.referenceOrd digits.search digits.bitWidth) binding lib pos

def Checks.null_pair : Prop :=
  NumericBinding.Library → ∀ (f : ScalarPair.Call)
    (slots : feelite.number.WideSlots) (s : feelite.feelite_decnum.DecimalScale) (op : Str) (x y : Option Number)
    (span : Span),
    x = none ∨ y = none →
    ScalarExtract.eval.builtin_scalar.evaluate slots s (ScalarPair.builtin f) op
      (pair (OperatorOperands.inject x) (OperatorOperands.inject y)) span =
        .ok (.Ok .Null, slots)

theorem null_pair : Checks.null_pair := by
  intro binding f slots s op x y span nil
  exact ScalarPair.null_argument slots f s op x y span (NumericBinding.pair binding span op x y) nil

end
end Feelite.ScalarEvaluation

#print axioms Feelite.ScalarEvaluation.observed
#print axioms Feelite.ScalarEvaluation.observedFromWords
#print axioms Feelite.ScalarEvaluation.context
#print axioms Feelite.ScalarEvaluation.contextFromWords
#print axioms Feelite.ScalarEvaluation.basic
#print axioms Feelite.ScalarEvaluation.basicFromWords
#print axioms Feelite.ScalarEvaluation.admission
#print axioms Feelite.ScalarEvaluation.bound
#print axioms Feelite.ScalarEvaluation.boundFromWords
#print axioms Feelite.ScalarEvaluation.null_pair
