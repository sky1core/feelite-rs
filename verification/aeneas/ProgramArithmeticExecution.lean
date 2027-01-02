import ProgramExecution
import ExactDelivery

namespace Feelite.ProgramProof

open Aeneas Aeneas.Std BoundarySpec DecimalStorage
open RestatementView (Run IsNarrow WideReads WideCopyValue WideNewValue stored toFixed ValidSlots)
open ExactStack
open ExactOperators (Calls Projection)
open ExactOperators.Checks (symbol operatorName)
open ProgramExtract.program (Program)
open ProgramExtract.environment (EvaluationLimits)
open ProgramExtract.evaluation_context (EvaluationContext)
open OutcomeCall.syntax.ast (Expr)
open OperandCall.value (Value)
open PowerBudgetExtract.eval.state (Evaluation)
open PowerBudgetExtract (Polls)
open OutcomeCall.eval (evaluate_host_aware_from_state)
open LinearExactExtract.eval.source_eval (evaluate)
open LinearExactExtract.eval.linear (LinearProgram)
open PowerDiagnostics (overflow)
open feelite.feelite_decnum.fixed_exact.normalized (ExactDecimal)
open private Feelite.ExactStack.published_number from ExactDelivery

noncomputable section

def arithmeticKernel (o : Operation) (a b : Number) := do
  let left ← feelite.number.Number.exact_operand_ref a
  let right ← feelite.number.Number.exact_operand_ref b
  feelite.feelite_decnum.fixed_exact.normalized.exact_arithmetic o left right

abbrev ArithmeticObservation := Evaluated → StackDelivery.Returned →
  Evaluation → Expr → Operation → Number → Number → Prop

def ExecutionFor (observe : ArithmeticObservation) : Prop :=
  ∀ (_calls : Calls) (_text : PowerDiagnostics.Text) (_projection : Projection)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (limits : EvaluationLimits)
    (e l r : Expr) (o : Operation) (a b : Number) (poll : Polls) (reply : Reply),
    poll ctx = .ok reply → LinearProgram.lower ⟨e, alloc.vec.Vec.new _⟩ = .ok p.program →
    e.kind = .Binary (symbol o) l r → l.kind = .Number a → r.kind = .Number b →
    let s := start i ctx limits
    let out := evaluate_host_aware_from_state.observed poll s p.program limits.steps
    match reply, Usize.checked_sub limits.steps 1#usize with
    | true, _ => out = .ok (.Err .Cancelled)
    | false, none => out = .ok (.Err (.Diagnostic (limit e.span (operatorName o))))
    | false, some _ =>
      (IsNarrow a ∧ IsNarrow b ∨ WideReads ∧ WideCopyValue) →
      let kernel := arithmeticKernel o a b
      (∀ d, kernel = .ok (.Ok d) →
        PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls
          (Fits 76 (RestatementView.value (toFixed d))) ∧
        BoundaryCallerPremises.OkOrElsePremise @feelite.core.option.Option.ok_or_else) →
      let raw := evaluate.answer.observed poll s p.program limits.steps
      let returns := ConstantReturns p 0 ∧ ConstantReturns p 1 ∧
        (∀ d, kernel = .ok (.Ok d) →
          SumBoundary.StorageReturnsAt s.wide_slots d)
      (∀ d w, kernel = .ok (.Ok d) → SumBoundary.storageChoice d = .ok (some (.Wide w)) →
        WideNewValue ∧ WideCopyValue) →
      (returns → ∃ r₁, raw = .ok r₁) ∧
      ((∀ d w, kernel = .ok (.Ok d) → SumBoundary.storageChoice d = .ok (some (.Wide w)) → WideReads) →
        (∀ r₁ r₂, raw = .ok r₁ → out = .ok r₂ →
          ∃ v : Evaluation, v.warnings.val = [] ∧ ValidSlots v.wide_slots ∧
            observe (.ok r₁) (.ok r₂) v e o a b) ∧
        (returns → ∃ r₂, out = .ok r₂))

def Checks.execute : Prop := ExecutionFor Delivered

def ArithmeticFacts (raw : Evaluated) (output : StackDelivery.Returned)
    (v : Evaluation) (e : Expr) (o : Operation) (a b : Number) : Prop :=
  let q := combined o (value (stored a)) (value (stored b))
  (Fits 76 q ∧ Published raw output v e o q) ∨
  (¬ Fits 76 q ∧ raw = .ok (.Err (overflow e.span (operatorName o)), v) ∧
    StackDelivery.reports v.warnings output (overflow e.span (operatorName o)))

private theorem run_of_ok {α : Type} {returns : Prop} {x : α} {post : α → Prop}
    (checked : post x) : Run returns (.ok x) post :=
  ⟨fun _ returned => Result.ok_injective returned ▸ checked, fun _ => ⟨x, rfl⟩⟩

private theorem accepted_of_publication (s : Evaluation) (e : Expr) (o : Operation) (a b : Number)
    (answer : Outcome Value × Evaluation) (output : core.result.Result OutcomeCall.outcome.EvaluationOutcome feelite.outcome.RuntimeFailure)
    (fit : Fits 76 (combined o (value (stored a)) (value (stored b))))
    (published : Published (.ok answer) (.ok output) s e o (combined o (value (stored a)) (value (stored b)))) :
    Delivered (.ok answer) (.ok output) s e o a b := by
  intro _ _
  have raw : ValidSlots answer.2.wide_slots ∧ {answer.2 with wide_slots := s.wide_slots} = s ∧
      ∃ n, answer.1 = .Ok (.Number n) ∧ Holds (stored n) (combined o (value (stored a)) (value (stored b))) ∧
        Canonical (stored n).1 ∧ ((stored n).2 = .Ok () ↔ Fits 38 (combined o (value (stored a)) (value (stored b)))) := by
    obtain ⟨n, ⟨after, eq, valid, kept⟩, held, normal, classified, _⟩ := published
    cases Result.ok_injective eq
    exact ⟨valid, kept, n, rfl, held, normal, classified⟩
  refine ⟨fun _ _ _ => ?_, fun _ _ _ _ => ?_, fun outside => (outside fit).elim⟩
  all_goals
    refine ⟨run_of_ok raw, fun _ => ⟨?_, fun _ => ⟨output, rfl⟩⟩⟩
    intro a' o' rawEq outEq
    cases Result.ok_injective rawEq
    cases Result.ok_injective outEq
    exact published

private theorem refused_of_overflow (s : Evaluation) (e : Expr) (o : Operation) (a b : Number)
    (output : core.result.Result OutcomeCall.outcome.EvaluationOutcome feelite.outcome.RuntimeFailure)
    (outside : ¬ Fits 76 (combined o (value (stored a)) (value (stored b))))
    (report : StackDelivery.reports s.warnings (.ok output) (overflow e.span (operatorName o))) :
    Delivered (.ok (.Err (overflow e.span (operatorName o)), s)) (.ok output) s e o a b := by
  intro _ _
  refine ⟨fun fit => (outside fit).elim, ?_, fun _ => ⟨run_of_ok rfl, run_of_ok report⟩⟩
  intro ha hb
  cases o with
  | Add => exact (outside (DecimalStorage.add ha hb)).elim
  | Subtract => exact (outside (DecimalStorage.sub ha hb)).elim
  | Multiply => exact (outside (DecimalStorage.mul ha hb)).elim

theorem execute_with_facts
    (core : Calls → BoundaryArithmeticProof.KernelCanonical
      feelite.feelite_decnum.fixed_exact.normalized.exact_arithmetic) :
    ExecutionFor ArithmeticFacts := by
  intro calls text projection p i ctx limits e l r o a b poll reply response compiled root lhs rhs
  cases reply with
  | true =>
    have spelling : (symbol o).text = .ok (operatorName o) := by cases o <;> rfl
    exact cancelled p i ctx limits poll e l r (symbol o) (operatorName o) a b compiled root lhs rhs spelling response
  | false =>
    have spelling : (symbol o).text = .ok (operatorName o) := by cases o <;> rfl
    cases charged : Usize.checked_sub limits.steps 1#usize
    · exact step_refused text p i ctx limits poll e l r (symbol o) (operatorName o) a b compiled root lhs rhs
        spelling response charged
    rename_i left
    dsimp only
    intro inputReads storage content
    let s := start i ctx limits
    let raw := evaluate.answer.observed poll s p.program limits.steps
    let out := evaluate_host_aware_from_state.observed poll s p.program limits.steps
    let q := combined o (value (stored a)) (value (stored b))
    let R := ∀ d, arithmeticKernel o a b = .ok (.Ok d) → SumBoundary.StorageReturnsAt s.wide_slots d
    let CopyReturns := ConstantReturns p 0 ∧ ConstantReturns p 1 ∧ R
    let OutputReads := ∀ d w, arithmeticKernel o a b = .ok (.Ok d) →
      SumBoundary.storageChoice d = .ok (some (.Wide w)) → WideReads
    have reads : WideReads ∨ IsNarrow a ∧ IsNarrow b :=
      inputReads.elim .inr (fun wide => .inl wide.1)
    have copies : IsNarrow a ∧ IsNarrow b ∨ WideCopyValue :=
      inputReads.imp id And.right
    have searched := calls.digits.search
    obtain ⟨code, rawModel⟩ := compiled_binary_answer poll s limits.steps left p e l r (symbol o) (operatorName o) a b compiled
      root lhs rhs spelling response charged copies
    have valid : ValidSlots s.wide_slots := by change (0 : Nat) < 8; decide
    have cleaned : s.warnings.val = [] := rfl
    have aRead := BoundaryFinalStatementTypes.operand_of_search searched a (fun wide => reads.resolve_right (wide ·.1))
    have bRead := BoundaryFinalStatementTypes.operand_of_search searched b (fun wide => reads.resolve_right (wide ·.2))
    obtain ⟨result, runner, correct⟩ := core calls o (stored a).1 (stored b).1
    rw [BoundaryArithmeticProof.combined_eq] at correct
    have computed : arithmeticKernel o a b = .ok result := by
      unfold arithmeticKernel
      rw [aRead, bRead]
      exact runner
    let direct := BinaryArithmetic.direct o
    have token : symbol o = OperatorOperands.token direct := by cases o <;> rfl
    have selected : BinaryArithmetic.selected s direct := by cases o <;> trivial
    have operation : feelite.eval.numeric.arithmetic s.wide_slots e.span direct a b =
        feelite.eval.numeric.fixed_stored_operation s.wide_slots e.span (operatorName o) o a b := by
      cases o <;> simp only [direct, BinaryArithmetic.direct, feelite.eval.numeric.arithmetic,
        feelite.eval.numeric.Arithmetic.text, operatorName, Std.bind_ok]
    rw [token, BinaryArithmetic.numbers s e.span direct a b selected, operation] at rawModel
    have arithmetic : feelite.eval.numeric.fixed_stored_operation s.wide_slots e.span (operatorName o) o a b =
        Std.bind (arithmeticKernel o a b) (fun result => match result with
          | .Ok d => feelite.eval.numeric.store_exact s.wide_slots e.span (operatorName o) d
          | .Err _ => failedWithSlots s.wide_slots (feelite.eval.numeric.range_overflow e.span (operatorName o))) := by
      rw [BoundaryArithmeticProof.core_eq]
      simp only [BoundaryArithmeticProof.withKernel, arithmeticKernel, bind_tc_eq, Std.bind_assoc]
      rfl
    rw [arithmetic, computed, Std.bind_ok] at rawModel
    have rejected (outside : ¬ Fits 76 q)
        (failed : raw = .ok (.Err (overflow e.span (operatorName o)), s)) :
        (CopyReturns → ∃ r₁, raw = .ok r₁) ∧
          (OutputReads → (∀ r₁ r₂, raw = .ok r₁ → out = .ok r₂ →
            ∃ v : Evaluation, v.warnings.val = [] ∧ ValidSlots v.wide_slots ∧
              ArithmeticFacts (.ok r₁) (.ok r₂) v e o a b) ∧ (CopyReturns → ∃ r₂, out = .ok r₂)) := by
      have report := StackDelivery.failed failed
      refine ⟨fun _ => ⟨_, failed⟩, fun _ => ⟨?_, fun _ => ⟨_, report.1⟩⟩⟩
      intro r₁ r₂ ran output
      have same := Result.ok_injective (ran.symm.trans failed)
      subst r₁
      change out = _ at output
      have reportOut : StackDelivery.reports s.warnings out (overflow e.span (operatorName o)) := report
      rw [output] at reportOut
      exact ⟨s, cleaned, valid, .inr ⟨outside, rfl, reportOut⟩⟩
    change (CopyReturns → ∃ r₁, raw = .ok r₁) ∧
      (OutputReads → (∀ r₁ r₂, raw = .ok r₁ → out = .ok r₂ →
        ∃ v : Evaluation, v.warnings.val = [] ∧ ValidSlots v.wide_slots ∧
          ArithmeticFacts (.ok r₁) (.ok r₂) v e o a b) ∧ (CopyReturns → ∃ r₂, out = .ok r₂))
    cases result with
    | Err err =>
      cases err
      have outside : ¬ Fits 76 q := fun small =>
        correct.1 ((BoundaryArithmeticProof.storable_iff q).mpr (DecimalStorage.capacity small))
      apply rejected outside
      dsimp only [raw]
      rw [rawModel]
      simp only [failedWithSlots, PowerDiagnostics.range_error text, Std.bind_ok, Std.uncurry_apply_pair]
    | Ok d =>
      have value : RestatementView.value (toFixed d) = q :=
        (BoundaryFinalStatementTypes.storage_value_eq _).trans
          ((BoundaryArithmeticProof.value_eq _).symm.trans correct.1)
      let supplied := (storage d computed).1
      let classified : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts
          (Fits 76 (RestatementView.value (toFixed d))) :=
        DecimalClassificationProved.storageContracts supplied
      by_cases fits : Fits 76 q
      · change raw = _ at rawModel
        dsimp only at rawModel
        have fit : Fits 76 (RestatementView.value (toFixed d)) := by rwa [value]
        have storeLib : SumBoundary.StorageContractsFor d := storage d computed
        have saved := store_exact_empty e.span (operatorName o) d storeLib fit (fun w h => (content d w computed h).1)
        have published {reply} (slots : feelite.number.WideSlots)
            (ran : feelite.eval.numeric.store_exact s.wide_slots e.span (operatorName o) d = .ok (reply, slots))
            (outputRead : OutputReads) :
            Published raw out s e o q ∧ ∃ r, out = .ok r := by
          obtain ⟨number, choice, same, ⟨tag, encoded, valid, _, allowed⟩, shape, representation⟩ := saved.1 (reply, slots) ran
          subst reply
          let after : Evaluation := {s with wide_slots := slots}
          have observed : raw = .ok (.Ok (.Number number), after) := by
            rw [rawModel, ran]
            exact Std.bind_ok _ _
          unfold raw at observed
          rw [code] at observed
          have fields := NumberStorageProof.encoded_fields (supplied.exponent fit) (toFixed d) tag
          rw [← encoded] at fields
          have held : Holds (stored number) q := by
            rw [fields]
            exact ⟨(BoundaryFinalStatementTypes.storage_value_eq _).symm.trans value, allowed⟩
          have canonical : Canonical (stored number).1 := by
            rw [fields]
            exact BoundaryArithmeticProof.canonical_of _ correct.2
          have canRead : WideReads ∨ IsNarrow number := by
            cases choice with
            | Narrow _ => exact .inr (representation ▸ trivial)
            | Wide w => exact .inl (outputRead d w computed shape)
          have outputTag := ExactStack.classifies held
          have publication := ExactOperators.publish projection text e.span (operatorName o) number held canRead
          have done := Feelite.ExactStack.published_number projection text poll s after limits.steps e o a b number q
            valid (by dsimp only [after]) observed held canonical outputTag canRead publication.1
          simpa only [raw, out, code] using done
        refine ⟨?_, fun readsOutput => ⟨?_, ?_⟩⟩
        · intro returns
          obtain ⟨⟨r, slots⟩, stored⟩ := saved.2 (returns.2.2 d computed)
          rw [rawModel]
          change ∃ r₁, Std.bind (feelite.eval.numeric.store_exact emptyWideSlots e.span (operatorName o) d) _ = .ok r₁
          rw [stored, Std.bind_ok]
          exact ⟨_, rfl⟩
        · intro r₁ r₂ ran output
          have rawRun := ran
          rw [rawModel] at ran
          obtain ⟨⟨reply, slots⟩, stored, _⟩ := NumberStorageProof.bind_returned ran
          have result := (published slots stored readsOutput).1
          rw [rawRun, output] at result
          exact ⟨s, cleaned, valid, .inl ⟨fits, result⟩⟩
        · intro returns
          obtain ⟨⟨reply, slots⟩, returned⟩ := saved.2 (returns.2.2 d computed)
          exact (published slots returned readsOutput).2
      · apply rejected fits
        have refused := (BoundaryCommon.store_exact (storage d computed).2 s.wide_slots e.span
          (operatorName o) d classified).2 (fun small => fits (value ▸ small))
        dsimp only [raw]
        rw [rawModel]
        simp only [refused, PowerDiagnostics.range_error text, Std.bind_ok, Std.uncurry_apply_pair]

theorem execute_of_core
    (core : Calls → BoundaryArithmeticProof.KernelCanonical
      feelite.feelite_decnum.fixed_exact.normalized.exact_arithmetic) :
    Checks.execute := by
  intro calls text projection p i ctx limits e l r o a b poll reply response compiled root lhs rhs
  have ran := execute_with_facts core calls text projection p i ctx limits e l r o a b
    poll reply response compiled root lhs rhs
  cases reply with
  | true => exact ran
  | false =>
    cases charged : Usize.checked_sub limits.steps 1#usize
    · simpa only [charged] using ran
    simp only [charged] at ran
    dsimp only
    intro reads storage content
    obtain ⟨raw, observed⟩ := ran reads storage content
    refine ⟨raw, fun readOutput => ?_⟩
    obtain ⟨checked, returned⟩ := observed readOutput
    refine ⟨?_, returned⟩
    intro r₁ r₂ rawRun outRun
    obtain ⟨v, clean, valid, facts⟩ := checked r₁ r₂ rawRun outRun
    refine ⟨v, clean, valid, ?_⟩
    rcases facts with ⟨fits, published⟩ | ⟨outside, rawEq, report⟩
    · exact accepted_of_publication v e o a b r₁ r₂ fits published
    · cases Result.ok_injective rawEq
      exact refused_of_overflow v e o a b r₂ outside report

end
end Feelite.ProgramProof
