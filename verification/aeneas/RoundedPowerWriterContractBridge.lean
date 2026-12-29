import RoundedPowerStageBoundProof
import RoundedPowerWriterCore

namespace Feelite.RoundedPowerWriterContractBridge

open Aeneas.Std

private theorem low_eq (n k : Nat) : RoundedPowerDigitWriter.lowDigits n k = RoundedPowerStageBoundDigitWriter.lowDigits n k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [RoundedPowerDigitWriter.lowDigits, RoundedPowerStageBoundDigitWriter.lowDigits, ih]

private theorem top_eq (n : Nat) : RoundedPowerDigitWriter.topDigits n = RoundedPowerStageBoundDigitWriter.topDigits n := by
  rw [RoundedPowerDigitWriter.topDigits, RoundedPowerStageBoundDigitWriter.topDigits]
  split
  · rfl
  · rw [top_eq (n / 10)]
termination_by n
decreasing_by omega

private theorem digits_eq (top : Nat) (blocks : List Nat) :
    RoundedPowerDigitWriter.writerDigits top blocks = RoundedPowerStageBoundDigitWriter.writerDigits top blocks := by
  induction blocks with
  | nil => exact top_eq top
  | cons word rest ih => simp only [RoundedPowerDigitWriter.writerDigits, RoundedPowerStageBoundDigitWriter.writerDigits, low_eq, ih]

private theorem split_fwd {n blocks top} (h : RoundedPowerDigitWriter.Split n blocks top) :
    RoundedPowerStageBoundDigitWriter.Split n blocks top := by
  induction h with
  | done top => exact .done top
  | step large division remainder _ rest => exact .step large division remainder rest

private theorem split_bwd {n blocks top} (h : RoundedPowerStageBoundDigitWriter.Split n blocks top) :
    RoundedPowerDigitWriter.Split n blocks top := by
  induction h with
  | done top => exact .done top
  | step large division remainder _ rest => exact .step large division remainder rest

theorem writer_result_iff (f : RoundedPowerDigitWriter.CoefficientDigitsFn) :
    RoundedPowerDigitWriter.WriterResult f ↔ RoundedPowerStageBoundDigitWriter.WriterResult f := by
  constructor
  · intro h words buffer
    obtain ⟨first, updated, blocks, top, run, block, len, keep, ascii⟩ := h words buffer
    rw [digits_eq] at len ascii
    exact ⟨first, updated, blocks, top, run, split_fwd block, len, keep, ascii⟩
  · intro h words buffer
    obtain ⟨first, updated, blocks, top, run, block, len, keep, ascii⟩ := h words buffer
    rw [← digits_eq] at len ascii
    exact ⟨first, updated, blocks, top, run, split_bwd block, len, keep, ascii⟩

def SameExtractedWriter : Prop :=
  feelite.feelite_decnum.fixed_decimal_coefficient.coefficient_into_decimal =
    PowerDigits.feelite_decnum.fixed_decimal_coefficient.coefficient_into_decimal

theorem stage_bound_of_provider
    (stageStd : RoundedPowerStageBoundProof.CoreContracts)
    (rpos : RoundedPowerStageBoundDigits.RPositionFor RoundedPowerStageBoundDigits.extractedRightmost)
    (trim : RoundedPowerWriterTrim.StdContracts)
    (divide : RoundedPowerWriterModel.DivisionPremise)
    (provider : RoundedPowerWriterModel.ProviderCorrespondence)
    (same : SameExtractedWriter) : RoundedPowerDriver.StageBound := by
  apply RoundedPowerStageBoundProof.stage_bound_holds stageStd rpos
  change feelite.feelite_decnum.fixed_decimal_coefficient.coefficient_into_decimal =
    PowerDigits.feelite_decnum.fixed_decimal_coefficient.coefficient_into_decimal at same
  rw [same]
  exact (writer_result_iff _).mp
    (RoundedPowerWriterModel.correspondence_writer_result trim divide provider)

#print axioms writer_result_iff
#print axioms stage_bound_of_provider

end Feelite.RoundedPowerWriterContractBridge
