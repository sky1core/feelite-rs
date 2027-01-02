import ProgramExecution
import BinaryDivision
import DivisionDelivery
import DivisionRounding

namespace Feelite.ProgramDivision

open Aeneas Aeneas.Std BoundarySpec DecimalStorage
open RestatementView (Run IsNarrow WideReads WideCopyValue WideNewValue stored toFixed)
open ProgramProof
open ExactOperators (Projection)
open ProgramExtract.program (Program)
open ProgramExtract.evaluation_context (EvaluationContext)
open PowerBudgetExtract (Polls)
open OutcomeCall.syntax.ast (Expr)
open LinearExactExtract.eval.linear (LinearProgram)
open BinaryExtract.eval (operate_binary)
open LinearExactExtract.eval.source_eval (evaluate)
open BinaryArithmetic (kind divisionKernel)
open OperandCall.value (Value)
open PowerBudgetExtract.eval.state (Evaluation)
open ProgramExtract.environment (EvaluationLimits)
open PowerDiagnostics (Text numeric overflow)
open BoundaryDivisionProof (fitsQuotient)
open BoundaryFinalStatementTypes (OperandSearch operand_of_search)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimal)
open private Feelite.BinaryArithmetic.quotient_call from BinaryDivision
open private Feelite.BoundaryDivisionProof.unfolded Feelite.BoundaryDivisionProof.bind_division
  Feelite.BoundaryDivisionProof.scale_iff from BoundaryDivisionProof

noncomputable section

def mode (p : Program) : DivisionKind :=
  match modeOf p.environment with
  | .Div => .Exact
  | .DivRound => .HalfEven (scaleOf p.environment)
  | .Floor => .Floor
  | .Ceil => .Ceil

def ResultFor := ResultAt (toStr "/")

def Full (p : Program) := FullAt (toStr "/") (mode p) p

def Checks.result : Prop :=
  ProgramTake → ∀ (_division : feelite.Feelite.DivisionCorePremises.Contracts)
    (_digits : PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True)
    (_text : Text) (_projection : Projection)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (limits : EvaluationLimits)
    (_configured : limitsOf p.environment = .ok limits)
    (e l r : Expr) (a b : Number) (polls : Polls)
    (_scale : (scaleOf p.environment).val ≤ 38)
    (_compiled : LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program)
    (_root : e.kind = .Binary .Divide l r)
    (_lhs : l.kind = .Number a) (_rhs : r.kind = .Number b)
    (_entered : polls ctx = .ok false),
    (IsNarrow a ∧ IsNarrow b ∨ WideReads ∧ WideCopyValue) →
    let kernel := BinaryArithmetic.divisionKernel (mode p) a b
    (∀ d, kernel = .ok (.Ok d) →
      BoundaryCallerPremises.OkOrElsePremise @feelite.core.option.Option.ok_or_else ∧
      (∀ w, SumBoundary.storageChoice d = .ok (some (.Wide w)) → WideNewValue ∧ WideCopyValue)) →
    (∀ d w, kernel = .ok (.Ok d) → SumBoundary.storageChoice d = .ok (some (.Wide w)) → WideReads) →
    let out := Program.evaluate_with_context.observed polls p none ctx
    match Usize.checked_sub limits.steps 1#usize with
    | none => out = .ok (.Err (.Diagnostic (mark i.source.source_id (ExactStack.limit e.span (toStr "/")))))
    | some _ =>
      Run (ConstantReturns p 0 ∧ ConstantReturns p 1 ∧
        (∀ d, kernel = .ok (.Ok d) → SumBoundary.StorageReturnsAt (start i ctx limits).wide_slots d))
        out (fun r => Full p i a b (.ok r))

private theorem division_body (s : Evaluation) (span : Span) (a b : Number)
    (r : feelite.Feelite.DivisionSpec.RawDivisionResult)
    (computed : divisionKernel (kind s) a b = .ok r) :
    operate_binary s span .Divide (.Number a) (.Number b) =
      Std.bind (match r with
        | .Ok d => feelite.eval.numeric.store_exact s.wide_slots span (toStr "/") d
        | .Err .ZeroDivisor => failedWithSlots s.wide_slots
            (feelite.eval.builtin_scalar.zero_divisor span (toStr "/"))
        | .Err .Unrepresentable => failedWithSlots s.wide_slots
            (feelite.eval.numeric.range_overflow span (toStr "/"))
        | .Err .NonTerminating => failedWithSlots s.wide_slots
            (feelite.eval.builtin_scalar.issue span (toStr "/") (toStr "INVALID_NUMBER")
              feelite.eval.builtin_scalar.INVALID_DECIMAL_MESSAGE))
        (fun (out, slots) => .ok ((match out with
            | .Ok n => .Ok (.Number n)
            | .Err e => .Err e), { s with wide_slots := slots })) := by
  change operate_binary s span (OperatorOperands.token (.Divide (kind s))) (.Number a) (.Number b) = _
  rw [BinaryArithmetic.numbers s span (.Divide (kind s)) a b rfl,
    Feelite.BinaryArithmetic.quotient_call,
    Feelite.BoundaryDivisionProof.unfolded, Feelite.BoundaryDivisionProof.bind_division computed]
  rfl

theorem result : Checks.result := by
  intro take division digits text projection p i ctx limits configured e l r a b polls scale compiled root lhs rhs entered
    inputReads kernel library outputReads
  let s := start i ctx limits
  let op := toStr "/"
  let out := Program.evaluate_with_context.observed polls p none ctx
  let q := value (stored a) / value (stored b)
  cases charged : Usize.checked_sub limits.steps 1#usize
  · exact (returned take polls p i ctx limits configured).2.2.1 _
      (step_refused text p i ctx limits polls e l r .Divide op a b compiled root lhs rhs rfl entered charged)
  rename_i leftSteps
  have selected : kind s = mode p := rfl
  have reads : WideReads ∨ IsNarrow a ∧ IsNarrow b :=
    inputReads.elim .inr (fun wide => .inl wide.1)
  have copies : IsNarrow a ∧ IsNarrow b ∨ RestatementView.WideCopyValue :=
    inputReads.imp id And.right
  obtain ⟨code, rawModel⟩ := compiled_binary_answer polls s limits.steps leftSteps p e l r .Divide op a b compiled root lhs rhs
    rfl entered charged copies
  have site : p.program.origin.operation.text p.program = .ok op := by rw [code]; rfl
  let span := p.program.origin.span
  have originSpan : span = e.span := by rw [show span = p.program.origin.span from rfl, code]; rfl
  have cleaned : s.warnings.val = [] := rfl
  have contract := digits.classification
  let search : OperandSearch := contract.search
  have report (diagnostic message : Str)
      (run : operate_binary s span .Divide (.Number a) (.Number b) =
        .ok (.Err (numeric span op diagnostic message), s)) :
      ∃ d, Reports d op i.source.source_id span diagnostic ∧ d.message = message ∧
        out = .ok (.Ok (.NullWithError d)) := by
    have delivery := deliver_numeric text projection p i ctx limits take configured polls s cleaned op site
      (fun reply => reply = .Err (numeric span op diagnostic message))
      (fun reply same => by rw [same, rawModel, ← originSpan]; exact run)
    exact delivery.1 rfl
  have complete {p : Prop} {α : Type} {x : α} {m : Result α} {property : α → Prop}
      (ran : m = .ok x) (good : property x) : Run p m property :=
    ⟨fun _ other => Result.ok_injective (ran.symm.trans other) ▸ good, fun _ => ⟨_, ran⟩⟩
  by_cases zero : value (stored b) = 0
  · obtain ⟨d, fields, _, ran⟩ := report _ _ (BinaryArithmetic.division_by_zero search text s span a b zero reads)
    apply complete ran
    exact ⟨fun _ => ⟨d, fields, rfl⟩, fun nz => (nz zero).elim, fun nz => (nz zero).elim⟩
  by_cases nonterm : mode p = .Exact ∧ ¬ Terminating q
  · have run := BinaryArithmetic.nonterminating search text division s span a b
      (selected.trans nonterm.1) zero nonterm.2 reads
    obtain ⟨d, fields, _, ran⟩ := report _ _ run
    apply complete ran
    exact ⟨fun z => (zero z).elim, fun _ _ _ => ⟨d, fields, rfl⟩,
      fun _ finite => (nonterm.2 (finite nonterm.1)).elim⟩
  have finite : mode p = .Exact → Terminating q := by
    intro exactMode
    by_contra h
    exact nonterm ⟨exactMode, h⟩
  obtain ⟨rational, required⟩ := DivisionPrecision.quotient_exists (mode p) q finite
  have requiredS : Quotient (kind s) q rational := selected.symm ▸ required
  have bound : s.automatic_scale.val ≤ 38 := scale
  have domain : feelite.Feelite.DivisionSpec.InDomain (kind s) := by
    have valid := BinaryArithmetic.valid s bound
    cases hk : kind s <;> simp only [hk, feelite.Feelite.DivisionSpec.InDomain, KindValid] at valid ⊢
    exact valid
  obtain ⟨actual, counted, large, small⟩ := feelite.Feelite.DivisionProof.checked_all division (stored a).1 (stored b).1 (kind s) domain
  have leftRead := operand_of_search search a (fun wide => reads.resolve_right (wide ·.1))
  have rightRead := operand_of_search search b (fun wide => reads.resolve_right (wide ·.2))
  have computed : divisionKernel (kind s) a b = .ok actual := by
    unfold divisionKernel
    rw [leftRead, rightRead]
    exact counted
  have base : feelite.Feelite.DivisionSpec.exactValue (stored a).1 / feelite.Feelite.DivisionSpec.exactValue (stored b).1 = q := by
    rw [BoundaryDivisionProof.value_eq, BoundaryDivisionProof.value_eq]
    rfl
  rw [base] at large small
  have necessary := ((BoundaryDivisionProof.quotient_iff (kind s) q rational).mp requiredS).2
  have overflow_of_raw (reject : ¬ fitsQuotient (mode p) q rational) :
      operate_binary s span .Divide (.Number a) (.Number b) = .ok (.Err (overflow span op), s) := by
    have rejectS : ¬ fitsQuotient (kind s) q rational := selected.symm ▸ reject
    by_cases excess : feelite.Feelite.DivisionProof.outsideRoundingRange (kind s) q
    · have error : actual = .Err .Unrepresentable := by
        have observed := large excess
        cases actual with
        | Ok _ => cases observed
        | Err err => cases observed; rfl
      rw [error] at computed
      rw [division_body s span a b _ computed]
      simp only [failedWithSlots, PowerDiagnostics.range_error text, Std.bind_ok]
      rfl
    · have notFit : ¬ Fits 76 rational :=
        fun hp => rejectS ((Feelite.BoundaryDivisionProof.scale_iff requiredS).mpr ⟨hp, excess⟩)
      have allowed := small excess
      cases actual with
      | Ok d =>
        have same : RestatementView.value (toFixed d) = rational := by
          have value := allowed.2.2
          unfold feelite.Feelite.DivisionSpec.HasRequiredValue at value
          rw [base, ← necessary] at value
          exact (BoundaryFinalStatementTypes.storage_value_eq _).trans ((BoundaryDivisionProof.value_eq _).symm.trans value)
        have computedP : kernel = .ok (.Ok d) := computed
        have lib := library d computedP
        have storageLib : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts
            (Fits 76 (RestatementView.value (toFixed d))) :=
          ⟨contract.contracts, fun _ => digits.exponent trivial, digits.branch, digits.fromResidual⟩
        have stopped := (BoundaryCommon.store_exact lib.1 s.wide_slots span op d storageLib).2
          (fun h => notFit (same ▸ h))
        rw [division_body s span a b _ computed]
        simp only [show toStr "/" = op from rfl, stopped, PowerDiagnostics.range_error text, Std.bind_ok]
      | Err failure =>
        cases failure with
        | ZeroDivisor =>
          exact (zero ((BoundaryDivisionProof.value_eq _).symm.trans allowed)).elim
        | NonTerminating =>
          have pass := allowed.2
          cases k : kind s with
          | Exact =>
            rw [k] at pass
            rw [base] at pass
            exact (pass ((BoundaryDivisionProof.terminating_iff q).mpr
              (finite (selected.symm.trans k)))).elim
          | Floor | Ceil | HalfEven _ => rw [k] at pass; exact pass.elim
        | Unrepresentable =>
          rw [division_body s span a b _ computed]
          simp only [failedWithSlots, PowerDiagnostics.range_error text, Std.bind_ok]
          rfl
  by_cases fitted : fitsQuotient (mode p) q rational
  · have inside := ((Feelite.BoundaryDivisionProof.scale_iff requiredS).mp (selected.symm ▸ fitted)).2
    have allowed := small inside
    have success : ∃ d, actual = .Ok d ∧ RestatementView.value (toFixed d) = rational := by
      cases actual with
      | Ok d =>
        have value := allowed.2.2
        unfold feelite.Feelite.DivisionSpec.HasRequiredValue at value
        rw [base, ← necessary] at value
        exact ⟨d, rfl, (BoundaryFinalStatementTypes.storage_value_eq _).trans ((BoundaryDivisionProof.value_eq _).symm.trans value)⟩
      | Err err =>
        cases err with
        | ZeroDivisor => exact (zero ((BoundaryDivisionProof.value_eq _).symm.trans allowed)).elim
        | NonTerminating =>
          have pass := allowed.2
          cases k : kind s with
          | Exact =>
            rw [k] at pass
            rw [base] at pass
            exact (pass ((BoundaryDivisionProof.terminating_iff q).mpr
              (finite (selected.symm.trans k)))).elim
          | Floor | Ceil | HalfEven _ => rw [k] at pass; exact pass.elim
        | Unrepresentable =>
          have impossible := allowed.2.2
          rw [base, ← necessary] at impossible
          exact (impossible ((BoundaryDivisionProof.storable_iff _).mpr (DecimalStorage.capacity fitted.1))).elim
    obtain ⟨d, rfl, kernelValue⟩ := success
    have computedP : divisionKernel (mode p) a b = .ok (.Ok d) := by rw [← selected]; exact computed
    have rules := library d computedP
    have storeLib : SumBoundary.StorageContractsFor d :=
      ⟨⟨contract, fun _ => digits.exponent trivial, digits.branch, digits.fromResidual⟩, rules.1⟩
    have storable : Fits 76 (RestatementView.value (toFixed d)) := kernelValue.symm ▸ fitted.1
    have storage := store_exact_empty span op d storeLib storable (fun w h => (rules.2 w h).1)
    rw [← originSpan, division_body s span a b _ computed] at rawModel
    have publish_result (saved : Outcome Number × feelite.number.WideSlots)
        (run : feelite.eval.numeric.store_exact emptyWideSlots span op d = .ok saved)
        (post : ∃ n choice, saved.1 = .Ok n ∧ NumberStorageSpec.ExactFields (toFixed d) (n, saved.2) ∧
          SumBoundary.storageChoice d = .ok (some choice) ∧ n = NumberStorageSpec.placeResult choice) :
        ∃ answer, out = .ok answer ∧ Full p i a b (.ok answer) := by
      obtain ⟨num, choice, same, ⟨classification, encoded, _, _, classified⟩, selectedStorage, number⟩ := post
      obtain ⟨reply, slots⟩ := saved
      dsimp only at same
      subst reply
      let final := { s with wide_slots := slots }
      have engine : evaluate.answer.observed polls s p.program limits.steps = .ok (.Ok (.Number num), final) := by
        rw [rawModel]
        change Std.bind (feelite.eval.numeric.store_exact emptyWideSlots span op d) _ = _
        rw [run, Std.bind_ok]
      have val := NumberStorageProof.encoded_fields (digits.exponent trivial) (toFixed d) classification
      rw [← encoded] at val
      have held : Holds (stored num) rational := by
        refine ⟨?_, ?_⟩
        · rw [val, value, ← BoundaryFinalStatementTypes.storage_value_eq, kernelValue]
        · rw [val]; exact classified
      have readable : WideReads ∨ IsNarrow num := by
        cases choice with
        | Narrow _ => exact .inr (number ▸ trivial)
        | Wide w => exact .inl (outputReads d w computedP selectedStorage)
      have delivery := deliver_numeric text projection p i ctx limits take configured polls final cleaned op site
        (fun reply => reply = .Ok (.Number num)) (fun reply eq => eq.symm ▸ engine)
      have publish := delivery.2 rfl held readable
      by_cases fitsPublic : Fits 38 rational
      · obtain ⟨value, held, tag, exposed⟩ := publish.1 fitsPublic
        exact ⟨_, exposed, ⟨fun z => (zero z).elim,
          fun _ exactMode infinite => (infinite (finite exactMode)).elim,
          fun _ _ => ⟨rational, required, fun _ =>
            ⟨fun _ => ⟨value, held, tag, rfl⟩, fun no => (no fitsPublic).elim⟩,
            fun no => (no fitted).elim⟩⟩⟩
      · obtain ⟨diagnostic, fields, exposed⟩ := publish.2 fitsPublic
        exact ⟨_, exposed, ⟨fun z => (zero z).elim,
          fun _ exactMode infinite => (infinite (finite exactMode)).elim,
          fun _ _ => ⟨rational, required, fun _ =>
            ⟨fun yes => (fitsPublic yes).elim, fun _ => ⟨diagnostic, fields, rfl⟩⟩,
             fun no => (no fitted).elim⟩⟩⟩
    refine ⟨?_, ?_⟩
    · intro answer ran
      obtain ⟨r, observed⟩ := engine_of_returned take p i ctx limits configured polls ran
      rw [rawModel] at observed
      obtain ⟨saved, returned, _⟩ := NumberStorageProof.bind_returned observed
      obtain ⟨other, known, published⟩ := publish_result saved returned (storage.1 saved returned)
      exact Result.ok_injective (known.symm.trans ran) ▸ published
    · intro returns
      obtain ⟨saved, returned⟩ := storage.2 (returns.2.2 d computedP)
      obtain ⟨other, known, _⟩ := publish_result saved returned (storage.1 saved returned)
      exact ⟨other, known⟩
  · have stopped := overflow_of_raw fitted
    obtain ⟨diagnostic, fields, message, exposed⟩ := report (toStr "NUMBER_OVERFLOW")
      (ExactStack.reason .Overflow) stopped
    apply complete exposed
    exact ⟨fun z => (zero z).elim,
      fun _ exactMode infinite => (infinite (finite exactMode)).elim,
      fun _ _ => ⟨rational, required, fun yes => (fitted yes).elim,
        fun _ => ⟨diagnostic, fields.range message, rfl⟩⟩⟩

end
end Feelite.ProgramDivision
