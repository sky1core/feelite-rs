import ArithmeticPrecision
import BoundaryResults
import BoundaryCallerSpec
import DecimalDivision
import ExactArithmeticWithNormalization
import OperatorOperands
import CoreWorld.ExactDecimalArithmeticPremises

namespace Feelite.LinkedArithmetic

open Aeneas Aeneas.Std BoundarySpec BoundaryCallerSpec
open DecimalStorage ArithmeticPrecision DecimalDivision
open DecimalArithmetic (Successful)
open feelite.number (WideSlots)
open RestatementView (Run ValidSlots WideReads IsNarrow StoreValue StoreReturns SelectsNarrow toFixed resultView)
abbrev Primitives : Prop := ExactArithmeticWithNormalization.RemainingPremises

theorem Primitives.remaining :
  Primitives → ExactArithmeticWithNormalization.RemainingPremises := by
  exact id

theorem primitives_iff :
  Primitives ↔ ExactArithmeticWithNormalization.RemainingPremises ∧
    ExactDecimalArithmeticPremises.WorkspaceFirstMutPremise feelite_decnum.core.slice.Slice.first_mut := by
  exact ⟨fun p => ⟨p, p.first⟩, And.left⟩

def operand (x : feelite.feelite_decnum.fixed_exact.normalized.ExactDecimalRef) :
    feelite_decnum.fixed_exact.normalized.ExactDecimalRef :=
  ⟨x.coefficient, x.exponent, x.negative⟩

def operation : Operation → feelite_decnum.fixed_exact.normalized.FixedExactOperation
  | .Add => .Add
  | .Subtract => .Subtract
  | .Multiply => .Multiply

def exactResult : feelite_decnum.fixed_exact.normalized.ExactDecimal →
    feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal
  | .Narrow d => .Narrow ⟨d.coefficient, d.exponent, d.negative⟩
  | .Wide d => .Wide ⟨d.coefficient, d.exponent, d.negative⟩

def result : ExactDecimalArithmeticSpec.ArithmeticResult → feelite.Feelite.ExactDecimalArithmeticSpec.ArithmeticResult
  | .Ok d => .Ok ⟨d.coefficient, d.exponent, d.negative⟩
  | .Err .Unrepresentable => .Err .Unrepresentable

theorem required :
  ∀ (op : Operation) (a b : PublicClassificationSpec.FixedExactDecimal),
    ExactDecimalArithmeticSpec.requiredValue (operation op) ⟨a.coefficient, a.exponent, a.negative⟩
      ⟨b.coefficient, b.exponent, b.negative⟩ =
      feelite.Feelite.ExactDecimalArithmeticSpec.requiredValue op a b := by
  intro op a b
  cases op <;> rfl

theorem correct :
  ∀ q r, ExactDecimalArithmeticPremises.Correct q r →
    feelite.Feelite.ExactDecimalArithmeticPremises.Correct q (result r) := by
  intro q r h
  cases r with
  | Ok d => exact ⟨h.1, h.2.zero, h.2.reduced⟩
  | Err e => cases e; exact ⟨h.1, trivial⟩

noncomputable def liftKernel (f : feelite_decnum.fixed_exact.normalized.FixedExactOperation →
    feelite_decnum.fixed_exact.normalized.ExactDecimalRef →
    feelite_decnum.fixed_exact.normalized.ExactDecimalRef →
    Result (core.result.Result feelite_decnum.fixed_exact.normalized.ExactDecimal
      feelite_decnum.fixed_exact.normalized.FixedExactError)) : feelite.Feelite.ExactDecimalArithmeticSpec.RefKernel := fun op a b => do
  let result ← f (operation op) (operand a) (operand b)
  match result with
  | .Ok d => .ok (.Ok (exactResult d))
  | .Err .Unrepresentable => .ok (.Err .Unrepresentable)

noncomputable def kernel := liftKernel feelite_decnum.fixed_exact.normalized.exact_arithmetic




private theorem integer_words_agree
    (p : ExactArithmeticWithNormalization.RemainingPremises)
    (search : BoundaryFinalStatementTypes.OperandSearch)
    (s : Slice U64) (size : s.val.length = 4) :
    feelite_decnum.payload.integer_words s = feelite.feelite_decnum.payload.integer_words s := by
  obtain ⟨⟨i, rest₀⟩, model⟩ := SliceSearch.nonzeroFromBack_ok s.val.length ⟨s, 0⟩
  obtain ⟨_, hr⟩ := ArithmeticWordSearch.premise p.search ⟨s, 0⟩ rfl (.inl size) i rest₀ model
  have coreSearch : ExactComparisonPremiseModels.RPositionPremise NumberMagnitude.extractedRPosition := by
    intro it start _ i rest found
    exact feelite.Feelite.DivisionWordSearch.premise search it start i rest found
  obtain ⟨_, hc⟩ := coreSearch ⟨s, 0⟩ rfl (by change s.val.length ≤ 8; omega) i rest₀ model
  unfold feelite_decnum.payload.integer_words feelite.feelite_decnum.payload.integer_words
  simp only [core.slice.Slice.iter, Std.bind_ok]
  change Std.bind (ExactDecimalArithmeticPremises.extractedRPosition ⟨s, 0⟩) _ =
    Std.bind (NumberMagnitude.extractedRPosition ⟨s, 0⟩) _
  rw [hr, hc]
  simp only [Std.bind_ok, Std.uncurry_apply_pair]
  cases i <;> rfl


private theorem operand_agree (p : ExactArithmeticWithNormalization.RemainingPremises)
    (search : BoundaryFinalStatementTypes.OperandSearch) (d : PublicClassificationSpec.FixedExactDecimal) :
    ExactDecimalArithmeticSpec.operand ⟨d.coefficient, d.exponent, d.negative⟩ = (do
      let r ← feelite.Feelite.ExactDecimalArithmeticSpec.operand d
      .ok (operand r)) := by
  unfold ExactDecimalArithmeticSpec.operand feelite.Feelite.ExactDecimalArithmeticSpec.operand
  unfold feelite_decnum.fixed_exact.normalized.ExactDecimalRef.from_wide
    feelite.feelite_decnum.fixed_exact.normalized.ExactDecimalRef.from_wide
  simp only [Std.lift, Std.bind_ok]
  unfold feelite_decnum.fixed_exact.normalized.ExactDecimalRef.from_words
    feelite.feelite_decnum.fixed_exact.normalized.ExactDecimalRef.from_words
  rw [integer_words_agree p search d.coefficient.to_slice (by simp [Array.val_to_slice,d.coefficient.property])]
  simp only [Std.bind_assoc, Std.bind_ok, operand]


theorem canonicalFromRemaining
    (p : ExactArithmeticWithNormalization.RemainingPremises)
    (search : BoundaryFinalStatementTypes.OperandSearch) :
    ∀ op a b, ∃ r, feelite.Feelite.ExactDecimalArithmeticSpec.withOperands kernel op a b = .ok r ∧
      feelite.Feelite.ExactDecimalArithmeticPremises.Correct (feelite.Feelite.ExactDecimalArithmeticSpec.requiredValue op a b) (resultView r) := by
  intro op a b
  obtain ⟨x, hx⟩ := BoundaryFinalStatementTypes.operand_returns search a
  obtain ⟨y, hy⟩ := BoundaryFinalStatementTypes.operand_returns search b
  have hx' : feelite.Feelite.ExactDecimalArithmeticSpec.operand a = .ok x := hx
  have hy' : feelite.Feelite.ExactDecimalArithmeticSpec.operand b = .ok y := hy
  have ax : ExactDecimalArithmeticSpec.operand ⟨a.coefficient, a.exponent, a.negative⟩ = .ok (operand x) := by
    rw [operand_agree p search, hx', Std.bind_ok]
  have by' : ExactDecimalArithmeticSpec.operand ⟨b.coefficient, b.exponent, b.negative⟩ = .ok (operand y) := by
    rw [operand_agree p search, hy', Std.bind_ok]
  obtain ⟨r, run, h⟩ := ExactArithmeticWithNormalization.canonical p (operation op)
    ⟨a.coefficient, a.exponent, a.negative⟩ ⟨b.coefficient, b.exponent, b.negative⟩
  have runKernel : feelite_decnum.fixed_exact.normalized.exact_arithmetic (operation op)
      (operand x) (operand y) = .ok r := by
    simpa only [ExactDecimalArithmeticSpec.run, ExactDecimalArithmeticSpec.withOperands, ax, by', Std.bind_ok] using run
  rw [required op a b] at h
  cases r with
  | Ok d =>
    refine ⟨.Ok (exactResult d), ?_, ?_⟩
    · simp only [feelite.Feelite.ExactDecimalArithmeticSpec.withOperands, hx', hy', Std.bind_ok, kernel, liftKernel, runKernel]
    · have h' := correct _ _ h
      convert h' using 1
      cases d <;> rfl
  | Err err =>
    cases err
    refine ⟨.Err .Unrepresentable, ?_, ?_⟩
    · simp only [feelite.Feelite.ExactDecimalArithmeticSpec.withOperands, hx', hy', Std.bind_ok, kernel, liftKernel, runKernel]
    · exact correct _ _ h

theorem canonical :
  Primitives → BoundaryFinalStatementTypes.OperandSearch →
  ∀ op a b, ∃ r, feelite.Feelite.ExactDecimalArithmeticSpec.withOperands kernel op a b = .ok r ∧
    feelite.Feelite.ExactDecimalArithmeticPremises.Correct (feelite.Feelite.ExactDecimalArithmeticSpec.requiredValue op a b) (resultView r) := by
  exact canonicalFromRemaining

noncomputable def linkedKernel (op : Operation) (a b : Number) := do
  let left ← feelite.number.Number.exact_operand_ref a
  let right ← feelite.number.Number.exact_operand_ref b
  kernel op left right

def LinkedContent (op : Operation) (a b : Number) : Prop :=
  ∀ d, linkedKernel op a b = .ok (.Ok d) → ¬ SelectsNarrow (toFixed d) → StoreValue

def LinkedReturns (slots : WideSlots) (op : Operation) (a b : Number) : Prop :=
  ∀ d, linkedKernel op a b = .ok (.Ok d) →
    NumberStorageSpec.StorageReturnsAt slots d

noncomputable def stored (slots : WideSlots) (span : Span) (label : Str)
    (op : Operation) (a b : Number) : SlotOutcome Number := do
  let result ← linkedKernel op a b
  match result with
  | .Ok d => feelite.eval.numeric.store_exact slots span label d
  | .Err .Unrepresentable =>
    let error ← feelite.eval.numeric.range_overflow span label
    .ok (.Err error, slots)

def ArithmeticAt (run : SlotOutcome Number) (slots : WideSlots) (span : Span) (label : Str)
    (op : Operation) (a b : Number) : Prop :=
  let q := combined op (value (RestatementView.stored a)) (value (RestatementView.stored b))
  (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
  (Fits 76 q → ValidSlots slots → LinkedContent op a b →
    Run (LinkedReturns slots op a b) run (fun (out, next) =>
      ∃ n, out = .Ok n ∧ Holds (RestatementView.stored n) q ∧
        Canonical (RestatementView.stored n).1 ∧ ValidSlots next)) ∧
  (¬ Fits 76 q →
    run = (do let out ← failed (feelite.eval.numeric.range_overflow span label); pure (out, slots)))

def ArithmeticExecutionTarget
    (f : WideSlots → Span → Str → Operation → Number → Number → SlotOutcome Number) : Prop :=
  ∀ slots span label op a b, ArithmeticAt (f slots span label op a b) slots span label op a b

private theorem stored_eq :
    stored = BoundaryArithmeticProof.withKernel kernel := by
  funext slots span label op a b
  unfold stored linkedKernel BoundaryArithmeticProof.withKernel
  simp only [bind_tc_eq, Std.bind_assoc]
  congr 1
  funext x
  congr 1
  funext y
  congr 1
  funext r
  cases r with
  | Ok d => rfl
  | Err e => cases e; rfl

private theorem execution (p : Primitives) (search : BoundaryFinalStatementTypes.OperandSearch)
    (library : NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts) :
    BoundaryResults.ArithmeticExecutionTarget (Fits 76) stored
      (BoundaryArithmeticProof.kernelInput kernel) := by
  rw [stored_eq]
  exact BoundaryArithmeticProof.with_kernel_holds kernel (canonical p search) search library

private theorem input_eq (op : Operation) (a b : Number)
    (d : feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal) :
    BoundaryArithmeticProof.kernelInput kernel op a b = .ok (some d) ↔
      linkedKernel op a b = .ok (.Ok d) := by
  let optionOf : feelite.Feelite.ExactDecimalArithmeticSpec.RawResult → Result (Option feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal) := fun
    | .Ok d => .ok (some d)
    | .Err _ => .ok none
  have eq : BoundaryArithmeticProof.kernelInput kernel op a b =
    Std.bind (linkedKernel op a b) optionOf := by
    unfold BoundaryArithmeticProof.kernelInput linkedKernel
    simp only [bind_tc_eq, Std.bind_assoc, optionOf]
    rfl
  rw [eq]
  refine ⟨?_, fun h => by rw [h, Std.bind_ok]⟩
  intro h
  obtain ⟨r, run, mapped⟩ := NumberStorageProof.bind_returned h
  cases r with
  | Err _ => cases Result.ok_injective mapped
  | Ok other =>
    have same := Option.some.inj (Result.ok_injective mapped)
    exact same ▸ run

private theorem kernel_value (arithmetic : Primitives)
    (search : BoundaryFinalStatementTypes.OperandSearch) (op : Operation) (a b : Number)
    (reads : WideReads ∨ IsNarrow a ∧ IsNarrow b)
    (d : feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal)
    (run : linkedKernel op a b = .ok (.Ok d)) :
    RestatementView.value (toFixed d) = combined op (value (RestatementView.stored a)) (value (RestatementView.stored b)) := by
  have lhs := BoundaryFinalStatementTypes.operand_of_search search a
    (fun wide => reads.resolve_right (fun narrow => wide narrow.1))
  have rhs := BoundaryFinalStatementTypes.operand_of_search search b
    (fun wide => reads.resolve_right (fun narrow => wide narrow.2))
  obtain ⟨x, hx⟩ := BoundaryFinalStatementTypes.operand_returns search (RestatementView.stored a).1
  obtain ⟨y, hy⟩ := BoundaryFinalStatementTypes.operand_returns search (RestatementView.stored b).1
  obtain ⟨r, execution, checked⟩ := canonical arithmetic search op (RestatementView.stored a).1 (RestatementView.stored b).1
  unfold linkedKernel at run
  rw [lhs, rhs] at run
  simp only [bind_tc_eq, hx, hy, Std.bind_ok] at run
  have hx' : feelite.Feelite.ExactDecimalArithmeticSpec.operand (RestatementView.stored a).1 = .ok x := hx
  have hy' : feelite.Feelite.ExactDecimalArithmeticSpec.operand (RestatementView.stored b).1 = .ok y := hy
  simp only [feelite.Feelite.ExactDecimalArithmeticSpec.withOperands, hx', hy', Std.bind_ok] at execution
  have same := Result.ok_injective (execution.symm.trans run)
  subst r
  rw [BoundaryFinalStatementTypes.storage_value_eq, ← BoundaryArithmeticProof.value_eq]
  exact checked.1.trans (BoundaryArithmeticProof.combined_eq op (RestatementView.stored a).1 (RestatementView.stored b).1)

theorem holds :
  Primitives → BoundaryFinalStatementTypes.OperandSearch → NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts → ArithmeticExecutionTarget stored := by
  intro p search library slots span label op a b reads
  have boundary := execution p search library slots span label op a b reads
  constructor
  · intro fit valid content
    have selected := boundary.1 fit valid (fun d h => content d ((input_eq op a b d).mp h))
    refine ⟨?_, ?_⟩
    · intro pair computed
      obtain ⟨n, eq, valid', hn, hc⟩ := selected.1 pair computed
      exact ⟨n, eq, hn, hc, valid'⟩
    · intro returns
      apply selected.2
      intro d hd
      dsimp only
      intro c hc
      have raw := (input_eq op a b d).mp hd
      rcases returns d raw with narrow | returnsWide
      · exact Or.inl narrow
      · by_cases narrow : SelectsNarrow (toFixed d)
        · exact Or.inl narrow
        · right
          have fitFixed : Fits 76 (RestatementView.value (toFixed d)) := by
            rwa [kernel_value p search op a b reads.symm d raw]
          have valueEq : DecimalStoredNumber.rational (toFixed d) = RestatementView.value (toFixed d) :=
            (BoundaryCommon.valueOf_eq _).symm.trans
              (BoundaryFinalStatementTypes.storage_value_eq _).symm
          let contracts := library.1 (toFixed d)
          have exponent := contracts.exponent fitFixed
          obtain ⟨tag, _, htag, store, _⟩ := DecimalStoredNumber.storage_selected
            (toFixed d) ⟨contracts.classification, fun _ => exponent, contracts.branch, contracts.fromResidual⟩
          obtain ⟨v, placed, fields, select⟩ := store (valueEq.symm ▸ fitFixed)
          have same := Result.ok_injective (htag.symm.trans hc)
          subst c
          cases v with
          | Narrow v =>
            exfalso
            obtain ⟨chosen, chosenRun, _, _, isNarrow⟩ :=
              NumberStorageProof.selected exponent (toFixed d) tag
            have same := Result.ok_injective (chosenRun.symm.trans select)
            exact narrow (isNarrow.mpr ⟨v, same⟩)
          | Wide v =>
            have hv : v = ⟨toFixed d, tag⟩ := by
              cases v
              cases fields
              rfl
            subst v
            exact returnsWide _ ((DecimalStoredNumber.stored_exact_eq d contracts.classification).trans placed)
  · intro outside
    rw [boundary.2 outside]
    simp only [failedWithSlots, failed, Std.bind_assoc, Std.bind_ok]
    rfl

theorem checked_of_execution :
  WideReads → StoreValue → StoreReturns →
    ∀ f, ArithmeticExecutionTarget f → BoundaryResults.CheckedArithmetic f := by
  intro reads content returns f hf slots span label op a b valid
  obtain ⟨fits, outside⟩ := hf slots span label op a b (.inr reads)
  refine ⟨fun fit => ?_, fun h => ?_⟩
  · have selected := fits fit valid (fun _ _ _ => content)
    obtain ⟨⟨out, next⟩, run⟩ := selected.2 (by
      intro d hd
      right
      intro w hw
      exact RestatementView.StoreReturnsAt.of_for ⟨returns.1 w, returns.2 ⟨w⟩⟩)
    obtain ⟨n, hn, hv, hc, valid'⟩ := selected.1 _ run
    subst out
    exact ⟨n, next, run, valid', hv, hc⟩
  · rw [outside h]
    simp only [failedWithSlots, failed, Std.bind_assoc, Std.bind_ok]
    rfl

private def liftRaw : ExactDecimalArithmeticSpec.RawResult → feelite.Feelite.ExactDecimalArithmeticSpec.RawResult
  | .Ok d => .Ok (exactResult d)
  | .Err .Unrepresentable => .Err .Unrepresentable

private theorem width_lift (r : ExactDecimalArithmeticSpec.RawResult) (h : ExactDecimalArithmeticPremises.WidthCanonical r) :
    feelite.Feelite.ExactDecimalArithmeticPremises.WidthCanonical (liftRaw r) := by
  cases r with
  | Err e => cases e; trivial
  | Ok d => cases d <;> exact h

private theorem correct_lift (q : ℚ) (r : ExactDecimalArithmeticSpec.RawResult)
    (h : ExactDecimalArithmeticPremises.Correct q (ExactDecimalArithmeticSpec.resultView r)) :
    feelite.Feelite.ExactDecimalArithmeticPremises.Correct q (feelite.Feelite.ExactDecimalArithmeticSpec.resultView (liftRaw r)) := by
  have h' := correct _ _ h
  convert h' using 1
  cases r with
  | Err e => cases e; rfl
  | Ok d => cases d <;> rfl

private theorem kernel_agrees_fixed (p : Primitives) (original : feelite.Feelite.ExactDecimalArithmeticPremises.Contracts)
    (search : BoundaryFinalStatementTypes.OperandSearch) (op : Operation) (a b : PublicClassificationSpec.FixedExactDecimal) :
    feelite.Feelite.ExactDecimalArithmeticSpec.withOperands feelite.feelite_decnum.fixed_exact.normalized.exact_arithmetic op a b =
    feelite.Feelite.ExactDecimalArithmeticSpec.withOperands kernel op a b := by
  obtain ⟨r, hr, hc, hw⟩ := feelite.Feelite.ExactDecimalArithmeticProof.kernel_correct original op a b
  obtain ⟨s, hs, sc, sw⟩ := ExactDecimalArithmeticProof.kernel_correct
    (ExactArithmeticFromWords.premiseSet (ArithmeticNormalizeKernel.premises p)) (operation op)
    ⟨a.coefficient, a.exponent, a.negative⟩ ⟨b.coefficient, b.exponent, b.negative⟩
  rw [required op a b] at sc
  have eq := feelite.Feelite.ExactDecimalArithmeticPremises.correct_result_unique hc (correct_lift _ _ sc) hw (width_lift s sw)
  have hs' : feelite.Feelite.ExactDecimalArithmeticSpec.withOperands kernel op a b = .ok (liftRaw s) := by
    unfold feelite.Feelite.ExactDecimalArithmeticSpec.withOperands
    unfold ExactDecimalArithmeticSpec.run ExactDecimalArithmeticSpec.withOperands at hs
    rw [operand_agree p search, operand_agree p search] at hs
    -- actual operands are shared, so extract returned reference values
    obtain ⟨x,hx⟩ := BoundaryFinalStatementTypes.operand_returns search a
    obtain ⟨y,hy⟩ := BoundaryFinalStatementTypes.operand_returns search b
    have hx' : feelite.Feelite.ExactDecimalArithmeticSpec.operand a = .ok x := hx
    have hy' : feelite.Feelite.ExactDecimalArithmeticSpec.operand b = .ok y := hy
    simp only [hx',hy',Std.bind_ok] at hs
    cases s with
    | Ok d => simp only [hx',hy',Std.bind_ok,kernel,liftKernel,hs,liftRaw]
    | Err e => cases e; simp only [hx',hy',Std.bind_ok,kernel,liftKernel,hs,liftRaw]
  exact hr.trans (eq ▸ hs'.symm)

private noncomputable def observedFixed (n : Number) : Result PublicClassificationSpec.FixedExactDecimal :=
  match n with
  | .Narrow _ => .ok (RestatementView.stored n).1
  | .Wide p => do
      let w ← RestatementView.deref p
      .ok w.numeric

private theorem observed_operand (search : BoundaryFinalStatementTypes.OperandSearch) (n : Number) :
    feelite.number.Number.exact_operand_ref n =
      Std.bind (observedFixed n) feelite.Feelite.ExactDecimalArithmeticSpec.operand := by
  cases n with
  | Narrow n =>
    rw [BoundaryFinalStatementTypes.operand_of_search search (.Narrow n) (fun h => (h trivial).elim)]
    simp only [observedFixed, Std.bind_ok]
    rfl
  | Wide p =>
    simp only [observedFixed, Std.bind_assoc, Std.bind_ok]
    rfl

theorem agrees :
  Primitives → BoundaryFinalStatementTypes.OperandSearch →
    feelite.Feelite.ExactDecimalArithmeticPremises.Contracts →
    feelite.eval.numeric.fixed_stored_operation = stored := by
  intro p search original
  rw [BoundaryArithmeticProof.core_eq, stored_eq]
  funext slots span label op a b
  unfold BoundaryArithmeticProof.withKernel
  rw [observed_operand search a, observed_operand search b]
  simp only [Std.bind_assoc]
  congr 1
  funext x
  -- commute independent observations after the first operand's successful construction
  obtain ⟨xr,hxr⟩ := BoundaryFinalStatementTypes.operand_returns search x
  have hx : feelite.Feelite.ExactDecimalArithmeticSpec.operand x = .ok xr := hxr
  rw [hx, Std.bind_ok, Std.bind_ok]
  congr 1
  funext y
  obtain ⟨yr,hyr⟩ := BoundaryFinalStatementTypes.operand_returns search y
  have hy : feelite.Feelite.ExactDecimalArithmeticSpec.operand y = .ok yr := hyr
  rw [hy, Std.bind_ok, Std.bind_ok]
  have eq := kernel_agrees_fixed p original search op x y
  simp only [feelite.Feelite.ExactDecimalArithmeticSpec.withOperands, hx, hy, Std.bind_ok] at eq
  rw [eq]

private theorem linked_eq_run (p : Primitives) (search : BoundaryFinalStatementTypes.OperandSearch)
    (op : Operation) (a b : Number) (reads : IsNarrow a ∧ IsNarrow b ∨ WideReads) :
    linkedKernel op a b = (do
      let r ← ExactDecimalArithmeticSpec.run (operation op)
        ⟨(RestatementView.stored a).1.coefficient, (RestatementView.stored a).1.exponent, (RestatementView.stored a).1.negative⟩
        ⟨(RestatementView.stored b).1.coefficient, (RestatementView.stored b).1.exponent, (RestatementView.stored b).1.negative⟩
      match r with
      | .Ok d => .ok (.Ok (exactResult d))
      | .Err .Unrepresentable => .ok (.Err .Unrepresentable)) := by
  unfold linkedKernel ExactDecimalArithmeticSpec.run ExactDecimalArithmeticSpec.withOperands
  rw [BoundaryFinalStatementTypes.operand_of_search search a (fun wide => reads.resolve_left (fun narrow => wide narrow.1)),
    BoundaryFinalStatementTypes.operand_of_search search b (fun wide => reads.resolve_left (fun narrow => wide narrow.2)),
    operand_agree p search, operand_agree p search]
  simp only [bind_tc_eq, Std.bind_assoc, Std.bind_ok]
  rfl

private theorem linked_representation (p : Primitives) (search : BoundaryFinalStatementTypes.OperandSearch)
    (op₁ op₂ : Operation) (a₁ b₁ a₂ b₂ : Number)
    (equal : combined op₁ (value (RestatementView.stored a₁)) (value (RestatementView.stored b₁)) =
      combined op₂ (value (RestatementView.stored a₂)) (value (RestatementView.stored b₂)))
    (reads₁ : IsNarrow a₁ ∧ IsNarrow b₁ ∨ WideReads)
    (reads₂ : IsNarrow a₂ ∧ IsNarrow b₂ ∨ WideReads) :
    linkedKernel op₁ a₁ b₁ = linkedKernel op₂ a₂ b₂ := by
  rw [linked_eq_run p search op₁ a₁ b₁ reads₁, linked_eq_run p search op₂ a₂ b₂ reads₂]
  rw [ExactArithmeticWithNormalization.representation p (operation op₁)
    ⟨(RestatementView.stored a₁).1.coefficient, (RestatementView.stored a₁).1.exponent, (RestatementView.stored a₁).1.negative⟩
    ⟨(RestatementView.stored b₁).1.coefficient, (RestatementView.stored b₁).1.exponent, (RestatementView.stored b₁).1.negative⟩
    (operation op₂)
    ⟨(RestatementView.stored a₂).1.coefficient, (RestatementView.stored a₂).1.exponent, (RestatementView.stored a₂).1.negative⟩
    ⟨(RestatementView.stored b₂).1.coefficient, (RestatementView.stored b₂).1.exponent, (RestatementView.stored b₂).1.negative⟩
    (by rw [required, required, BoundaryArithmeticProof.combined_eq, BoundaryArithmeticProof.combined_eq]; exact equal)]

private theorem linked_canonical (p : Primitives) (search : BoundaryFinalStatementTypes.OperandSearch)
    (op : Operation) (a b : Number) (reads : IsNarrow a ∧ IsNarrow b ∨ WideReads) :
    ∃ r, linkedKernel op a b = .ok r ∧
      feelite.Feelite.ExactDecimalArithmeticPremises.Correct
        (feelite.Feelite.ExactDecimalArithmeticSpec.requiredValue op (RestatementView.stored a).1 (RestatementView.stored b).1)
        (resultView r) := by
  have lhs := BoundaryFinalStatementTypes.operand_of_search search a
    (fun wide => reads.resolve_left (fun narrow => wide narrow.1))
  have rhs := BoundaryFinalStatementTypes.operand_of_search search b
    (fun wide => reads.resolve_left (fun narrow => wide narrow.2))
  obtain ⟨r, run, checked⟩ := canonical p search op (RestatementView.stored a).1 (RestatementView.stored b).1
  refine ⟨r, ?_, checked⟩
  unfold linkedKernel
  rw [lhs, rhs]
  exact run

private theorem linked_fit (p : Primitives) (search : BoundaryFinalStatementTypes.OperandSearch)
    (op : Operation) (a b : Number) (reads : IsNarrow a ∧ IsNarrow b ∨ WideReads)
    (fit : Fits 76 (combined op (value (RestatementView.stored a)) (value (RestatementView.stored b)))) :
    ∃ d, linkedKernel op a b = .ok (.Ok d) ∧ Fits 76 (RestatementView.value (toFixed d)) := by
  obtain ⟨r, run, hr⟩ := linked_canonical p search op a b reads
  rw [BoundaryArithmeticProof.combined_eq] at hr
  cases r with
  | Ok d => exact ⟨d, run, (kernel_value p search op a b reads.symm d run).symm ▸ fit⟩
  | Err err =>
    cases err
    exact (hr.1 ((BoundaryArithmeticProof.storable_iff _).mpr (capacity fit))).elim

private theorem invalid_wide_slot (slots : WideSlots) (w : feelite.number.WideNumber)
    (invalid : ¬ ValidSlots slots) :
    feelite.number.WideSlots.store slots w = .fail .arrayOutOfBounds := by
  have outside : slots.slots.val[slots.next.val]? = none := by
    apply List.getElem?_eq_none
    rw [slots.slots.property]
    exact Nat.le_of_not_gt invalid
  unfold feelite.number.WideSlots.store
  simp only [Std.lift, Std.bind_ok]
  rw [feelite.number.WideSlots.store_loop, Std.loop.eq_1]
  simp only [feelite.number.WideSlots.store_loop.body, Array.index_mut_usize,
    Array.index_usize]
  change slots.slots[slots.next]? = none at outside
  rw [outside]
  simp only [bind_tc_eq, Std.bind_fail]

private theorem store_representation
    (library : NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts)
    (d : feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal)
    (fit : Fits 76 (RestatementView.value (toFixed d)))
    (content : ¬ SelectsNarrow (toFixed d) → StoreValue) :
    ∃ n : Number, ∀ slots span label out next,
    feelite.eval.numeric.store_exact slots span label d = .ok (out, next) →
      out = .Ok n ∧ (ValidSlots slots → ValidSlots next) := by
  let f := toFixed d
  let contracts := library.1 f
  have exponent := contracts.exponent fit
  have valueEq : DecimalStoredNumber.rational f = RestatementView.value f :=
    (BoundaryCommon.valueOf_eq _).symm.trans
      (BoundaryFinalStatementTypes.storage_value_eq _).symm
  obtain ⟨tag, _, htag, store, _⟩ := DecimalStoredNumber.storage_selected
    f ⟨contracts.classification, fun _ => exponent, contracts.branch, contracts.fromResidual⟩
  obtain ⟨selected, placed, fields, select⟩ := store (valueEq.symm ▸ fit)
  have exactChoice := (DecimalStoredNumber.stored_exact_eq d contracts.classification).trans placed
  have run (slots : WideSlots) (span : Span) (label : Str) :
      feelite.eval.numeric.store_exact slots span label d =
      Std.bind (feelite.number.NumberStorage.place selected slots) (fun (n, s) => .ok (.Ok n, s)) := by
    have runEq : feelite.eval.numeric.store_exact slots span label d =
      Std.bind (match d with
        | .Narrow n => feelite.number.decimal_text.stored_narrow_number n
        | .Wide n => feelite.number.decimal_text.stored_number n) (fun o => do
        let r ← feelite.core.option.Option.ok_or_else
          feelite.eval.numeric.store_exact.closure.Insts.CoreOpsFunctionFnOnceTupleEvaluationFailure o (span,label)
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue val =>
          let (n, slots1) ← feelite.number.NumberStorage.place val slots
          .ok (core.result.Result.Ok n, slots1)
        | .Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Number (core.convert.FromSame feelite.eval.failure.EvaluationFailure) residual
          .ok (r1, slots)) := by
      cases d <;> rfl
    rw [runEq]
    let callback := feelite.eval.numeric.store_exact.closure.Insts.CoreOpsFunctionFnOnceTupleEvaluationFailure
    have choice : feelite.core.option.Option.ok_or_else callback (some selected) (span, label) =
        BoundaryCallerPremises.okOrElseModel callback (some selected) (span, label) :=
      library.2 callback (some selected) (span,label)
    cases d <;> simp only at exactChoice ⊢ <;>
      erw [exactChoice, Std.bind_ok, choice] <;>
      simp only [BoundaryCallerPremises.okOrElseModel, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch] <;> rfl
  cases selected with
  | Narrow v =>
    refine ⟨.Narrow v, ?_⟩
    intro slots span label out next h
    rw [run] at h
    simp only [feelite.number.NumberStorage.place, Std.bind_ok] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl, id⟩
  | Wide v =>
    have narrow : ¬ SelectsNarrow f := by
      intro h
      obtain ⟨chosen, chosenRun, _, _, isNarrow⟩ :=
        NumberStorageProof.selected exponent f tag
      have same := Result.ok_injective (chosenRun.symm.trans select)
      obtain ⟨n, hn⟩ := isNarrow.mp h
      rw [same] at hn
      cases hn
    have hv : v = ⟨f, tag⟩ := by
      have h1 : v.numeric = f := congrArg Prod.fst fields
      have h2 : v.public_domain = tag := congrArg Prod.snd fields
      cases v
      simp only at h1 h2
      simp [h1, h2]
    subst v
    refine ⟨.Wide ⟨⟨f,tag⟩⟩, ?_⟩
    intro slots span label out next h
    rw [run] at h
    obtain ⟨⟨n, actual⟩, placedRun, result⟩ := NumberStorageProof.bind_returned h
    have valid : ValidSlots slots := by
      by_contra invalid
      rw [feelite.number.NumberStorage.place, invalid_wide_slot slots _ invalid] at placedRun
      simp only [Std.bind_fail] at placedRun
      exact Std.fail_not_ok placedRun
    obtain ⟨eqn, validNext⟩ := (NumberStorageProof.place.2 (content narrow) ⟨f,tag⟩ slots valid).1 _ placedRun
    have pair := Result.ok_injective result
    obtain ⟨eqOut, eqNext⟩ := Prod.mk.inj pair
    exact ⟨eqOut.symm.trans (congrArg core.result.Result.Ok eqn), fun _ => eqNext ▸ validNext⟩

theorem representation :
  Primitives → BoundaryFinalStatementTypes.OperandSearch → NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  ∀ slots₁ slots₂ span label op₁ op₂ a₁ b₁ a₂ b₂,
    combined op₁ (value (RestatementView.stored a₁)) (value (RestatementView.stored b₁)) =
      combined op₂ (value (RestatementView.stored a₂)) (value (RestatementView.stored b₂)) →
    (IsNarrow a₁ ∧ IsNarrow b₁ ∨ WideReads) → (IsNarrow a₂ ∧ IsNarrow b₂ ∨ WideReads) →
    let first := stored slots₁ span label op₁ a₁ b₁
    let second := stored slots₂ span label op₂ a₂ b₂
    (slots₁ = slots₂ → first = second) ∧
    ((Fits 76 (combined op₁ (value (RestatementView.stored a₁)) (value (RestatementView.stored b₁))) →
        LinkedContent op₁ a₁ b₁) →
      (Fits 76 (combined op₂ (value (RestatementView.stored a₂)) (value (RestatementView.stored b₂))) →
        LinkedContent op₂ a₂ b₂) →
      ∀ out₁ out₂ next₁ next₂, first = .ok (out₁, next₁) → second = .ok (out₂, next₂) →
        (ValidSlots slots₁ → ValidSlots next₁) ∧ (ValidSlots slots₂ → ValidSlots next₂) ∧
        match out₁, out₂ with
        | .Ok n₁, .Ok n₂ => RestatementView.stored n₁ = RestatementView.stored n₂
        | .Err e₁, .Err e₂ => e₁ = e₂
        | _, _ => False) ∧
    (Fits 76 (combined op₁ (value (RestatementView.stored a₁)) (value (RestatementView.stored b₁))) →
      ValidSlots slots₁ → LinkedContent op₁ a₁ b₁ → LinkedReturns slots₁ op₁ a₁ b₁ →
      ∃ r, first = .ok r) ∧
    (Fits 76 (combined op₂ (value (RestatementView.stored a₂)) (value (RestatementView.stored b₂))) →
      ValidSlots slots₂ → LinkedContent op₂ a₂ b₂ → LinkedReturns slots₂ op₂ a₂ b₂ →
      ∃ r, second = .ok r) := by
  intro p search library slots₁ slots₂ span label op₁ op₂ a₁ b₁ a₂ b₂ equal reads₁ reads₂ first second
  have same := linked_representation p search op₁ op₂ a₁ b₁ a₂ b₂ equal reads₁ reads₂
  have h₁ := holds p search library slots₁ span label op₁ a₁ b₁ reads₁
  have h₂ := holds p search library slots₂ span label op₂ a₂ b₂ reads₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro eq
    subst slots₂
    unfold first second stored
    rw [same]
  · intro content₁ content₂ out₁ out₂ next₁ next₂ r₁ r₂
    by_cases fit : Fits 76 (combined op₁ (value (RestatementView.stored a₁)) (value (RestatementView.stored b₁)))
    · obtain ⟨d, run, fd⟩ := linked_fit p search op₁ a₁ b₁ reads₁ fit
      have run₂ := same.symm.trans run
      obtain ⟨n, observe⟩ := store_representation library d fd (content₁ fit d run)
      unfold first stored at r₁
      unfold second stored at r₂
      simp only [run, Std.bind_ok] at r₁
      simp only [run₂, Std.bind_ok] at r₂
      obtain ⟨out_eq₁, valid₁⟩ := observe _ _ _ _ _ r₁
      obtain ⟨out_eq₂, valid₂⟩ := observe _ _ _ _ _ r₂
      subst out₁
      subst out₂
      exact ⟨valid₁, valid₂, rfl⟩
    · have outside₂ : ¬ Fits 76 (combined op₂ (value (RestatementView.stored a₂)) (value (RestatementView.stored b₂))) := equal ▸ fit
      unfold first at r₁
      unfold second at r₂
      rw [h₁.2 fit] at r₁
      rw [h₂.2 outside₂] at r₂
      simp only [failed, Std.bind_assoc, Std.bind_ok] at r₁ r₂
      obtain ⟨e, he, pair₁⟩ := NumberStorageProof.bind_returned r₁
      rw [he, Std.bind_ok] at r₂
      have r₁ := pair₁
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective r₁)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective r₂)
      exact ⟨id,id,rfl⟩
  · intro fit valid content returns
    exact (h₁.1 fit valid content).2 returns
  · intro fit valid content returns
    exact (h₂.1 fit valid content).2 returns

abbrev Divide := WideSlots → Span → Str → Array Number 2#usize → DivisionKind → SlotOutcome Number

noncomputable def dispatch
    (f : WideSlots → Span → Str → Operation → Number → Number → SlotOutcome Number)
    (divide : Divide) (slots : WideSlots) (span : Span) (op : Arithmetic) (a b : Number) : SlotOutcome Number :=
  match op with
  | .Plus => f slots span (toStr "+") .Add a b
  | .Minus => f slots span (toStr "-") .Subtract a b
  | .Multiply => f slots span (toStr "*") .Multiply a b
  | .Divide kind => divide slots span (toStr "/") (Array.make 2#usize [a, b]) kind

theorem operator_eq :
  feelite.eval.numeric.arithmetic =
      dispatch feelite.eval.numeric.fixed_stored_operation feelite.eval.builtin_scalar.fixed_division := by
  funext slots span op a b
  cases op <;> simp only [feelite.eval.numeric.arithmetic, feelite.eval.numeric.Arithmetic.text,
    dispatch, Std.bind_ok]


theorem arithmetic :
  Primitives → BoundaryFinalStatementTypes.OperandSearch → NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  ∀ (divide : Divide) slots span a b,
    let run := dispatch stored divide slots span
    ArithmeticAt (run .Plus a b) slots span (toStr "+") .Add a b ∧
    ArithmeticAt (run .Minus a b) slots span (toStr "-") .Subtract a b ∧
    ArithmeticAt (run .Multiply a b) slots span (toStr "*") .Multiply a b := by
  intro p search library divide slots span a b
  have arith := holds p search library
  exact ⟨arith slots span (toStr "+") .Add a b, arith slots span (toStr "-") .Subtract a b,
    arith slots span (toStr "*") .Multiply a b⟩

open private division_with_storage from DecimalDivision

private theorem division_at (division : feelite.Feelite.DivisionCorePremises.Contracts)
    (search : BoundaryFinalStatementTypes.OperandSearch)
    (library : NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts)
    (slots : WideSlots) (span : Span) (label : Str) (a b : Number) (kind : DivisionKind)
    (valid : KindValid kind) : DivisionAtExecution slots (divisionRun slots span label a b kind) span label a b kind := by
  intro reads
  obtain ⟨zero, infinite, quotient⟩ := division_with_storage division search slots span label a b kind valid reads
  obtain ⟨f, hf⟩ := (feelite.Feelite.DivisionProof.stored_iff_fits 0).mpr
    ((BoundaryDivisionProof.storable_iff 0).mpr (capacity (DecimalStorage.zero 76)))
  have ffit : Fits 76 (RestatementView.value f) := by
    rw [BoundaryFinalStatementTypes.storage_value_eq, ← BoundaryDivisionProof.value_eq, hf]
    exact DecimalStorage.zero 76
  have c := library.1 f
  exact ⟨zero, infinite, fun r nz qr => quotient r nz qr library.2
    ⟨c.classification, fun _ => c.exponent ffit, c.branch, c.fromResidual⟩⟩

theorem operators :
  Primitives → BoundaryFinalStatementTypes.OperandSearch → feelite.Feelite.DivisionCorePremises.Contracts →
  NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  ∀ slots span (op : Arithmetic) a b,
    let run := dispatch stored feelite.eval.builtin_scalar.fixed_division slots span op a b
    match op with
    | .Plus => ArithmeticAt run slots span (toStr "+") .Add a b
    | .Minus => ArithmeticAt run slots span (toStr "-") .Subtract a b
    | .Multiply => ArithmeticAt run slots span (toStr "*") .Multiply a b
    | .Divide kind => KindValid kind → DivisionAtExecution slots run span (toStr "/") a b kind := by
  intro p search division library slots span op a b
  have ar := arithmetic p search library feelite.eval.builtin_scalar.fixed_division slots span a b
  cases op with
  | Plus => exact ar.1
  | Minus => exact ar.2.1
  | Multiply => exact ar.2.2
  | Divide kind =>
    dsimp only
    intro valid
    exact division_at division search library slots span (toStr "/") a b kind valid

theorem success_iff :
  Primitives → BoundaryFinalStatementTypes.OperandSearch → NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  ∀ slots span label op a b,
    let q := combined op (value (RestatementView.stored a)) (value (RestatementView.stored b))
    let run := stored slots span label op a b
    (Successful run q → (IsNarrow a ∧ IsNarrow b ∨ WideReads) → Fits 76 q) ∧
    (Fits 76 q → ValidSlots slots → (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
      LinkedContent op a b →
      Run (LinkedReturns slots op a b) run (fun (out, next) =>
        ∃ n, out = .Ok n ∧ Holds (RestatementView.stored n) q ∧
          Canonical (RestatementView.stored n).1 ∧ ValidSlots next)) := by
  intro p search library slots span label op a b
  refine ⟨?_, fun fit valid reads => (holds p search library slots span label op a b reads).1 fit valid⟩
  intro success reads
  exact (DecimalArithmetic.success_iff_for (execution p search library) slots span label op a b).1 success reads.symm

theorem overflows :
  Primitives → BoundaryFinalStatementTypes.OperandSearch → NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  WideReads →
  ∀ d e : ℕ, d ≤ 76 → e ≤ 76 → 76 < d + e →
    ∃ a b : Number, Classified (RestatementView.stored a) ∧ Classified (RestatementView.stored b) ∧
      Fits d (value (RestatementView.stored a)) ∧ Fits e (value (RestatementView.stored b)) ∧
      ∀ slots op span label,
        let q := combined op (value (RestatementView.stored a)) (value (RestatementView.stored b))
        Excess (77 - d) q ∧ ¬ Fits 76 q ∧ Storable q ∧
        stored slots span label op a b =
          (do let out ← failed (feelite.eval.numeric.range_overflow span label); pure (out, slots)) := by
  intro p search library reads d e hd he wide
  obtain ⟨a, b, ha, hb, fa, fb, bad⟩ := ArithmeticPrecision.overflows_for (execution p search library)
    (fun f => (library.1 f).classification) hd he wide
  refine ⟨a,b,ha,hb,fa,fb,?_⟩
  intro slots op span label
  obtain ⟨extra, outside, machine, run⟩ := bad slots op span label
  exact ⟨extra, outside, machine, (holds p search library slots span label op a b (.inr reads)).2 outside⟩
theorem calls_iff :
  Primitives → BoundaryFinalStatementTypes.OperandSearch → NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  ∀ d e : ℕ, d ≤ 76 → e ≤ 76 →
  ∀ slots op span label,
    let success := fun a b => Successful (stored slots span label op a b)
      (combined op (value (RestatementView.stored a)) (value (RestatementView.stored b)))
    ((∀ a b, Fits d (value (RestatementView.stored a)) → Fits e (value (RestatementView.stored b)) →
      success a b) → d + e ≤ 76) ∧
    (d + e ≤ 76 →
      ∀ a b, Fits d (value (RestatementView.stored a)) → Fits e (value (RestatementView.stored b)) →
        ValidSlots slots → (IsNarrow a ∧ IsNarrow b ∨ WideReads) → LinkedContent op a b →
        let q := combined op (value (RestatementView.stored a)) (value (RestatementView.stored b))
        Run (LinkedReturns slots op a b) (stored slots span label op a b) (fun (out, next) =>
          ∃ n, out = .Ok n ∧ Holds (RestatementView.stored n) q ∧
            Canonical (RestatementView.stored n).1 ∧ ValidSlots next)) := by
  intro p search library d e hd he slots op span label
  refine ⟨(ArithmeticPrecision.calls_iff_for (execution p search library) hd he op slots span label).1, ?_⟩
  intro space a b ha hb valid reads content
  exact (holds p search library slots span label op a b reads).1
    ((ArithmeticPrecision.all_iff hd he op).mpr space _ _ ha hb) valid content

open OperatorOperands (Join ordinary wrap label)

def arithmeticOp : Operation → Arithmetic
  | .Add => .Plus
  | .Subtract => .Minus
  | .Multiply => .Multiply

theorem value_call_of_target :
  BoundaryResults.CheckedArithmetic stored →
  ∀ divide join slots span op a b, ValidSlots slots →
    let symbol := label (arithmeticOp op)
    let q := combined op (value (RestatementView.stored a)) (value (RestatementView.stored b))
    let run := ordinary (dispatch stored divide) join slots span (arithmeticOp op) (.Number a) (.Number b)
    (Fits 76 q → ∃ n next, run = .ok (.Ok (.Number n), next) ∧ ValidSlots next ∧
      Holds (RestatementView.stored n) q ∧ Canonical (RestatementView.stored n).1) ∧
    (¬ Fits 76 q → run = (do let out ← failed (feelite.eval.numeric.range_overflow span symbol); pure (out, slots))) := by
  intro target divide join slots span op a b valid symbol q run
  have eq : run = wrap (stored slots span symbol op a b) := by
    unfold run
    rw [OperatorOperands.numbers]
    cases op <;> rfl
  rw [eq]
  obtain ⟨fits, overflow⟩ := target slots span symbol op a b valid
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨n, next, hn, valid', hv, hc⟩ := fits h
    exact ⟨n, next, by rw [hn, OperatorOperands.wrap_ok], valid', hv, hc⟩
  · rw [overflow h]
    exact OperatorOperands.wrap_failed _ _

theorem value_call :
  Primitives → BoundaryFinalStatementTypes.OperandSearch → NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  ∀ divide join slots span op a b,
    let symbol := label (arithmeticOp op)
    let q := combined op (value (RestatementView.stored a)) (value (RestatementView.stored b))
    let run := ordinary (dispatch stored divide) join slots span (arithmeticOp op) (.Number a) (.Number b)
    (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
    (Fits 76 q → ValidSlots slots → LinkedContent op a b →
      Run (LinkedReturns slots op a b) run (fun (out, next) =>
        ∃ n, out = .Ok (.Number n) ∧ ValidSlots next ∧
          Holds (RestatementView.stored n) q ∧ Canonical (RestatementView.stored n).1)) ∧
    (¬ Fits 76 q → run = (do let out ← failed (feelite.eval.numeric.range_overflow span symbol); pure (out, slots))) := by
  intro p search library divide join slots span op a b symbol q run reads
  have eq : run = wrap (stored slots span symbol op a b) := by
    unfold run
    rw [OperatorOperands.numbers]
    cases op <;> rfl
  rw [eq]
  obtain ⟨fits, overflow⟩ := holds p search library slots span symbol op a b reads
  refine ⟨fun fit valid content => ?_, fun h => ?_⟩
  · have selected := fits fit valid content
    refine ⟨?_, ?_⟩
    · intro pair computed
      obtain ⟨⟨out, next⟩, raw, mapped⟩ := NumberStorageProof.bind_returned computed
      obtain ⟨n, hn, hv, hc, valid'⟩ := selected.1 _ raw
      subst out
      have eq := Result.ok_injective mapped
      subst pair
      exact ⟨n, rfl, valid', hv, hc⟩
    · intro condition
      obtain ⟨⟨out, next⟩, raw⟩ := selected.2 condition
      obtain ⟨n, hn, _, _, _⟩ := selected.1 _ raw
      subst out
      exact ⟨(.Ok (.Number n), next), by rw [raw, OperatorOperands.wrap_ok]⟩
  · rw [overflow h]
    simp only [failed, Std.bind_assoc, Std.bind_ok]
    simp only [OperatorOperands.wrap, Std.bind_assoc, Std.bind_ok, pure_tc_eq]
    rfl

theorem division_call :
  feelite.Feelite.DivisionCorePremises.Contracts → NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts →
  ∀ join slots span a b kind, KindValid kind →
    let divide := feelite.eval.builtin_scalar.fixed_division
    let result := divisionRun slots span (toStr "/") a b kind
    ordinary (dispatch stored divide) join slots span (.Divide kind) (.Number a) (.Number b) =
      wrap result ∧ (BoundaryFinalStatementTypes.OperandSearch → DivisionAtExecution slots result span (toStr "/") a b kind) := by
  intro division library join slots span a b kind valid divide result
  exact ⟨OperatorOperands.numbers _ _ _ _ _ _ _, fun search =>
    division_at division search library slots span (toStr "/") a b kind valid⟩

theorem value_overflows :
  Primitives → BoundaryFinalStatementTypes.OperandSearch → NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts → WideReads →
  ∀ d e : ℕ, d ≤ 76 → e ≤ 76 → 76 < d + e →
    ∃ a b : Number, Classified (RestatementView.stored a) ∧ Classified (RestatementView.stored b) ∧
      Fits d (value (RestatementView.stored a)) ∧ Fits e (value (RestatementView.stored b)) ∧
      ∀ slots op span divide join,
        let q := combined op (value (RestatementView.stored a)) (value (RestatementView.stored b))
        let run := ordinary (dispatch stored divide) join slots span (arithmeticOp op) (.Number a) (.Number b)
        ¬ Fits 76 q ∧ Storable q ∧
        run = (do let out ← failed (feelite.eval.numeric.range_overflow span (label (arithmeticOp op)));
                  pure (out, slots)) := by
  intro p search library reads d e hd he wide
  obtain ⟨a, b, ha, hb, fa, fb, bad⟩ := overflows p search library reads d e hd he wide
  refine ⟨a,b,ha,hb,fa,fb,?_⟩
  intro slots op span divide join q run
  obtain ⟨_, outside, machine, _⟩ := bad slots op span (label (arithmeticOp op))
  exact ⟨outside, machine, (value_call p search library divide join slots span op a b (.inr reads)).2 outside⟩

end Feelite.LinkedArithmetic

#print axioms Feelite.BoundaryArithmeticProof.core_eq
#print axioms Feelite.BoundaryArithmeticProof.with_kernel_holds
#print axioms Feelite.LinkedArithmetic.Primitives.remaining
#print axioms Feelite.LinkedArithmetic.primitives_iff
#print axioms Feelite.LinkedArithmetic.required
#print axioms Feelite.LinkedArithmetic.correct
#print axioms Feelite.LinkedArithmetic.canonical
#print axioms Feelite.LinkedArithmetic.holds
#print axioms Feelite.LinkedArithmetic.agrees
#print axioms Feelite.LinkedArithmetic.representation
#print axioms Feelite.LinkedArithmetic.operator_eq
#print axioms Feelite.LinkedArithmetic.arithmetic
#print axioms Feelite.LinkedArithmetic.operators
#print axioms Feelite.LinkedArithmetic.success_iff
#print axioms Feelite.LinkedArithmetic.overflows
#print axioms Feelite.LinkedArithmetic.calls_iff
#print axioms Feelite.LinkedArithmetic.value_call
#print axioms Feelite.LinkedArithmetic.division_call
#print axioms Feelite.LinkedArithmetic.value_overflows
