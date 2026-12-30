import LinkedPowerCalls
import RoundedPowerComposition
import RoundedPowerStageBoundProof
import RoundedPowerWriterContractBridge
import RoundedPowerKernelBridge
import BoundaryPowerProof
import DecimalPower

namespace Feelite.LinkedPower

open Aeneas Aeneas.Std Result
open BoundarySpec
open BoundaryPowerSpec hiding Span Number Failure Outcome DivisionKind
open PublicClassificationSpec (coefficientValue)
open RestatementView (stored ValidSlots IsNarrow WideReads StoreValue)
open feelite.number (WideSlots)
open feelite.eval.numeric (IntegerExponent)
open RoundedPowerDriver (StageBound CoreUnits NoWideStorage driveBeforeStorage)
open PowerOperation (SameOptionValue)
open DecimalStorage (Fits)
open private Feelite.PowerOperation.returned_after_stage Feelite.PowerOperation.returned_narrow_from_fixed from RoundedPowerOperationCoherence
open BoundaryCallerPremises BoundaryPowerPremises feelite.Feelite
open RoundedPowerStageBoundDigits (RPositionFor extractedRightmost)
open RoundedPowerKernelBridge (base buffer report)

theorem kernel (p : RoundedPowerComposition.Premises)
    (gap : ExactComparisonPremiseModels.AbsDiffPremise PowerStage.feelite_decnum.core.num.I64.abs_diff) :
    KernelStage := by
  intro b n s inv w hb hn hs hp hcol hmem
  obtain ⟨outcome, rest, call, meets, final⟩ :=
    RoundedPowerComposition.stage p gap (base b) n s inv (buffer w) ⟨hb, hn, hs, hp, hcol, hmem⟩
  refine ⟨report outcome, PowerStageLink.workspace rest,
    PowerStageLink.stage_ok b n s inv w outcome rest call, ?_, ?_⟩
  · rw [RoundedPowerStageHalfEven.meets_iff] at meets
    cases outcome <;> exact meets
  · intro c t split canonical room refineAgain
    apply final c t split canonical room
    cases outcome <;> simp_all [report]

open BoundaryFinalStatementTypes (PowerLibraryContracts)
open RoundedPowerKernelBridge (returned_preparation)

private theorem stored_execution (stage : KernelStage) (bound : StageBound) (std : CoreUnits)
    (domain : PublicClassificationPremises.Contracts ∧ PublicClassificationSpec.I64ToI32Contract)
    (integers : feelite.Feelite.IntegerProjectionPremises.Contracts) (exponents : ExponentContracts)
    (lib : PowerLibraryContracts) : StoredExecutionResults := by
  intro slots stops span base exponent scale remaining left n out validSlots hs hr returned content
  unfold operate PowerOperation.operateWith at returned
  obtain ⟨⟨request, next⟩, prepared, returned⟩ := NumberStorageProof.bind_returned returned
  simp only [Std.uncurry_apply_pair] at returned
  cases request with
  | Err _ => cases Result.ok_injective returned
  | Ok request =>
    have preparation := returned_preparation integers exponents lib hs prepared
    cases request with
    | Ready result =>
      cases Result.ok_injective returned
      obtain ⟨rfl, _, fits, classified⟩ := preparation
      exact ⟨stored n, rfl, fits, classified, validSlots⟩
    | Certify operands =>
      have run := PowerOperation.lifted_number returned
      have requests := preparation.2
      have sameSlots := preparation.1
      subst next
      have stageContent : NoWideStorage (driveBeforeStorage PowerStageLink.stage stops operands remaining)
          operands.negative ∨ StoreValue := by
        rcases content with narrow | store
        · left
          intro c e beforeLeft beforeRun
          obtain ⟨number, same, fixed⟩ := Feelite.PowerOperation.returned_after_stage (fun _ _ _ _ => rfl) run beforeRun
          cases RoundedPowerDriver.Ended.value.inj same
          exact Feelite.PowerOperation.returned_narrow_from_fixed domain.2 fixed narrow
        · exact Or.inr store
      obtain ⟨validOut, _, r, within, rounds, holds⟩ :=
        (drive_holds stage bound std domain slots stops span operands _ scale remaining
          validSlots requests hs hr stageContent).1 (.value n, left) out run
      refine ⟨stored n, rfl, ?_, holds.2, validOut⟩
      change Fits 76 (numberValue (stored n))
      rw [holds.1]
      exact DecimalPower.rounded_fits hs within rounds

theorem operation (integers : feelite.Feelite.IntegerProjectionPremises.Contracts) (exponents : ExponentContracts)
    (lib : PowerLibraryContracts)
    (p : RoundedPowerComposition.Premises)
    (gap : ExactComparisonPremiseModels.AbsDiffPremise PowerStage.feelite_decnum.core.num.I64.abs_diff)
    (std : RoundedPowerDriver.CoreUnits)
    (domain : PublicClassificationPremises.Contracts ∧ PublicClassificationSpec.I64ToI32Contract)
    (stageStd : RoundedPowerStageBoundProof.CoreContracts)
    (rpos : RPositionFor extractedRightmost) :
    PowerOperation.OperationExecutionTarget feelite.LinkedPower.eval.numeric.finish_integer_power
      PowerStageLink.stage ∧ StoredExecutionResults := by
  have divide := WordDivisionModel.powerWriter_of_correspondence p.divideWriter
  have writer : RoundedPowerWriterContractBridge.SameExtractedWriter := rfl
  have bound := RoundedPowerWriterContractBridge.stage_bound_of_provider stageStd rpos p.trim
    divide p.writer writer
  exact ⟨PowerOperation.execution_of_prepare_and_drive (BoundaryPowerProof.holds integers exponents lib)
    (drive_holds (kernel p gap) bound std domain), stored_execution (kernel p gap) bound std domain integers exponents lib⟩

theorem operate_representation_publication :
  OperationTarget →
  ∀ slots₁ slots₂ stops₁ stops₂ span base₁ base₂ exponent₁ exponent₂ scale₁ scale₂
    remaining₁ remaining₂ left₁ left₂ a b out₁ out₂,
    ValidSlots slots₁ → ValidSlots slots₂ →
    scale₁.val ≤ 38 → scale₂.val ≤ 38 →
    remaining₁.val ≤ 2 ^ 20 → remaining₂.val ≤ 2 ^ 20 →
    SameOptionValue base₁ base₂ → SameOptionValue exponent₁ exponent₂ →
    scale₁.val = scale₂.val →
    operate slots₁ stops₁ span base₁ exponent₁ scale₁ remaining₁ = .ok ((.value (some a), left₁), out₁) →
    operate slots₂ stops₂ span base₂ exponent₂ scale₂ remaining₂ = .ok ((.value (some b), left₂), out₂) →
    ∃ v w, RestatementView.stored a = v ∧ RestatementView.stored b = w ∧ ValidSlots out₁ ∧ ValidSlots out₂ ∧
      value v = value w ∧ (v.2 = .Ok () ↔ w.2 = .Ok ()) := by
  intro target slots₁ slots₂ stops₁ stops₂ span base₁ base₂ exponent₁ exponent₂ scale₁ scale₂
    remaining₁ remaining₂ left₁ left₂ a b out₁ out₂ valid₁ valid₂ hs₁ hs₂ hr₁ hr₂
    base exponent scale run₁ run₂
  have agreement := operate_representation_agreement target slots₁ slots₂ stops₁ stops₂ span base₁ base₂ exponent₁ exponent₂
    scale₁ scale₂ remaining₁ remaining₂ left₁ left₂ (.value (some a)) (.value (some b)) out₁ out₂
    valid₁ valid₂ hs₁ hs₂ hr₁ hr₂ base exponent scale run₁ run₂ trivial trivial
  have same : value (stored a) = value (stored b) := by
    simpa [PowerOperation.RepresentationAgreement, BoundaryPowerSpec.numberValue, BoundarySpec.value] using agreement
  obtain ⟨validOut₁, validOut₂, publication⟩ :=
    returned_number_publication_equiv target slots₁ slots₂ stops₁ stops₂ span span base₁ base₂ exponent₁ exponent₂
      scale₁ scale₂ remaining₁ remaining₂ left₁ left₂ a b out₁ out₂
      valid₁ valid₂ hs₁ hs₂ hr₁ hr₂ run₁ run₂
  exact ⟨stored a, stored b, rfl, rfl, validOut₁, validOut₂, same, publication same⟩

end Feelite.LinkedPower

#print axioms Feelite.PowerStageLink.fields
#print axioms Feelite.PowerStageLink.stage_ok
#print axioms Feelite.LinkedPower.finish_holds
#print axioms Feelite.LinkedPower.kernel
#print axioms Feelite.LinkedPower.drive_holds
#print axioms Feelite.LinkedPower.operation
#print axioms Feelite.LinkedPower.operate_returned_number
#print axioms Feelite.LinkedPower.operate_returned_equal
#print axioms Feelite.LinkedPower.operate_observed_outcomes
#print axioms Feelite.LinkedPower.operate_number_publication
#print axioms Feelite.LinkedPower.operate_precision_witness_if_numeric
#print axioms Feelite.LinkedPower.operate_representation_agreement
#print axioms Feelite.LinkedPower.returned_number_publication_equiv
#print axioms Feelite.LinkedPower.operate_representation_publication
