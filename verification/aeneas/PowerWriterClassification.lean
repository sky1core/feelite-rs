import CoreWriter
import RoundedPowerLinked
import BoundaryArithmeticProof

namespace Feelite.PowerWriterClassification

open Aeneas Aeneas.Std BoundarySpec BoundaryCallerPremises BoundaryPowerPremises feelite.Feelite
open DecimalStorage (Fits)
open BoundaryPowerSpec (numberValue holdsNumber)
open RestatementView (stored IsNarrow WideReads ValidSlots SelectsNarrow StoreValue Run toFixed)
open feelite.feelite_decnum.fixed_exact.normalized (exact_arithmetic)
open feelite.number (WideSlots NarrowNumber)

open BoundaryArithmeticProof (combined_eq value_eq storable_iff core_eq withKernel)
open RestatementView (resultView)

open RoundedPowerStageBoundDigits (RPositionFor extractedRightmost)
open RoundedPowerWriterContractBridge (SameExtractedWriter)
open RoundedPowerWriterModel (coefficientIntoDecimalModel)
open PowerWriter.feelite_decnum.fixed_decimal_coefficient (coefficient_into_decimal)

theorem writer_agreement_iff (provider : RoundedPowerDigitWriter.WriterResult
    PowerDigits.feelite_decnum.fixed_decimal_coefficient.coefficient_into_decimal) :
    PublicClassificationPremises.CoefficientDigitsPremise coefficient_into_decimal ↔ SameExtractedWriter := by
  constructor
  · intro writer
    exact CoefficientWriterAgreement.writer_eq writer provider
  · intro same
    change coefficient_into_decimal =
      PowerDigits.feelite_decnum.fixed_decimal_coefficient.coefficient_into_decimal at same
    rw [same]
    exact (CoefficientWriterAgreement.writer_iff _).mp provider

theorem arithmetic (search : BoundaryFinalStatementTypes.OperandSearch) :
  PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True →
  BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
  ExactDecimalArithmeticPremises.Contracts →
  ∀ slots span operation op a b, ValidSlots slots →
    (IsNarrow a ∧ IsNarrow b ∨ WideReads) →
    let q := combined op (numberValue (stored a)) (numberValue (stored b))
    let run := feelite.eval.numeric.fixed_stored_operation slots span operation op a b
    let kernel := do
      let left ← feelite.number.Number.exact_operand_ref a
      let right ← feelite.number.Number.exact_operand_ref b
      exact_arithmetic op left right
    (Fits 76 q → ∃ d, kernel = .ok (.Ok d) ∧
      ((¬ SelectsNarrow (toFixed d) → StoreValue) →
        Run (NumberStorageSpec.ReturnsAt slots (toFixed d)) run (fun (outcome, next) =>
          ValidSlots next ∧ ∃ n, outcome = .Ok n ∧
            ((SelectsNarrow (toFixed d) ∨ StoreValue) → holdsNumber n q ∧ Canonical (stored n).1)))) ∧
    (¬ Fits 76 q → run = (do
      let failure ← feelite.eval.numeric.range_overflow span operation
      .ok (.Err failure, slots))) := by
  intro storage okOrElse kernel slots span operation op a b valid reads
  dsimp only
  have readA : ¬ IsNarrow a → WideReads := fun wide =>
    reads.resolve_left (fun narrow => wide narrow.1)
  have readB : ¬ IsNarrow b → WideReads := fun wide =>
    reads.resolve_left (fun narrow => wide narrow.2)
  have operandA := BoundaryFinalStatementTypes.operand_of_search search a readA
  have operandB := BoundaryFinalStatementTypes.operand_of_search search b readB
  obtain ⟨x, hx⟩ := BoundaryFinalStatementTypes.operand_returns search (stored a).1
  obtain ⟨y, hy⟩ := BoundaryFinalStatementTypes.operand_returns search (stored b).1
  obtain ⟨result, run, correct⟩ := ExactDecimalArithmeticProof.canonical_holds kernel op (stored a).1 (stored b).1
  rw [combined_eq] at correct
  have evaluated : exact_arithmetic op x y = .ok result := by
    have hx' : ExactDecimalArithmeticSpec.operand (stored a).1 = .ok x := hx
    have hy' : ExactDecimalArithmeticSpec.operand (stored b).1 = .ok y := hy
    simpa only [ExactDecimalArithmeticSpec.withOperands, hx', hy', Std.bind_ok] using (show ExactDecimalArithmeticSpec.withOperands exact_arithmetic op (stored a).1 (stored b).1 = _ from run)
  have library : NumberStorageSpec.ExactStoreContracts PublicClassificationPremises.Contracts :=
    ⟨fun _ => ⟨storage.classification, fun _ => storage.exponent trivial,
      storage.branch, storage.fromResidual⟩, okOrElse⟩
  have readRun : BoundaryResults.arithmeticInput op a b = (match result with
      | .Ok d => .ok (some d)
      | .Err _ => .ok none) := by
    unfold BoundaryResults.arithmeticInput
    simp only [operandA.trans hx, operandB.trans hy, Std.bind_ok, evaluated]
    cases result <;> rfl
  have arith := BoundaryArithmeticProof.holds kernel search library slots span operation op a b reads
  rw [readRun] at arith
  have storedFit {q : ℚ} (fit : Fits 76 q) : ExactDecimalArithmeticSpec.FitsStorage q :=
    (storable_iff q).mpr (DecimalStorage.capacity fit)
  refine ⟨?_, arith.2⟩
  intro fit
  cases result with
  | Err error =>
    cases error
    exact False.elim (correct.1 (storedFit fit))
  | Ok d =>
    refine ⟨d, ?_, ?_⟩
    · simp only [operandA.trans hx, operandB.trans hy, bind_tc_ok, evaluated]
    intro content
    have outcomes := arith.1 fit valid (fun d' ran wide => by
      cases Option.some.inj (Result.ok_injective ran)
      exact content wide)
    refine ⟨?_, ?_⟩
    · intro result got
      obtain ⟨n, eq, validOut, holds⟩ := outcomes.1 result got
      exact ⟨validOut, n, eq, fun _ => holds⟩
    · intro returns
      apply outcomes.2
      intro d' ran
      dsimp only
      intro c classified
      have same : d' = d := (Option.some.inj (Result.ok_injective ran)).symm
      subst d'
      rcases returns with narrow | ⟨classification, executed, wide⟩
      · exact Or.inl narrow
      · cases Result.ok_injective (executed.symm.trans classified)
        exact Or.inr wide

theorem operation :
  feelite.Feelite.IntegerProjectionPremises.Contracts → ExponentContracts →
  BoundaryFinalStatementTypes.PowerLibraryContracts → RoundedPowerComposition.Premises →
  ExactComparisonPremiseModels.AbsDiffPremise PowerStage.feelite_decnum.core.num.I64.abs_diff →
  RoundedPowerDriver.CoreUnits → (PublicClassificationPremises.Contracts ∧ PublicClassificationSpec.I64ToI32Contract) →
  RoundedPowerStageBoundProof.CoreContracts → RPositionFor extractedRightmost →
  PowerOperation.OperationExecutionTarget feelite.LinkedPower.eval.numeric.finish_integer_power
    PowerStageLink.stage ∧ LinkedPower.StoredExecutionResults := LinkedPower.operation

end Feelite.PowerWriterClassification

#print axioms Feelite.PowerWriterClassification.model
#print axioms Feelite.PowerWriterClassification.core_iff
#print axioms Feelite.PowerWriterClassification.writer_agreement_iff
#print axioms Feelite.PowerWriterClassification.arithmetic
#print axioms Feelite.PowerWriterClassification.operation
