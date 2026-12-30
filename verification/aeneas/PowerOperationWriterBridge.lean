import PowerOperationSpec
import RoundedPowerDriverProof
import BoundaryPowerProof
import RoundedPowerWriterContractBridge

namespace Feelite.PowerOperation

open BoundaryCallerPremises feelite.Feelite
open RoundedPowerDriver (KernelStage CoreUnits DriveTarget drive_holds)
open RoundedPowerStageBoundProof (CoreContracts)
open RoundedPowerStageBoundDigits (RPositionFor extractedRightmost)
open RoundedPowerWriterContractBridge (SameExtractedWriter stage_bound_of_provider)

theorem drive_holds_with_writer_provider (kernel : KernelStage) (std : CoreUnits)
    (domain : PublicClassificationPremises.Contracts ∧ PublicClassificationSpec.I64ToI32Contract) (stageStd : CoreContracts)
    (rpos : RPositionFor extractedRightmost)
    (trim : RoundedPowerWriterTrim.StdContracts)
    (divide : RoundedPowerWriterModel.DivisionPremise)
    (provider : RoundedPowerWriterModel.ProviderCorrespondence)
    (same : SameExtractedWriter) : DriveTarget :=
  drive_holds kernel (stage_bound_of_provider stageStd rpos trim divide provider same) std domain

theorem operation_holds_with_writer_provider (integers : feelite.Feelite.IntegerProjectionPremises.Contracts)
    (exponents : ExponentContracts) (lib : BoundaryFinalStatementTypes.PowerLibraryContracts)
    (kernel : KernelStage)
    (std : CoreUnits) (domain : PublicClassificationPremises.Contracts ∧ PublicClassificationSpec.I64ToI32Contract) (stageStd : CoreContracts)
    (rpos : RPositionFor extractedRightmost)
    (trim : RoundedPowerWriterTrim.StdContracts)
    (divide : RoundedPowerWriterModel.DivisionPremise)
    (provider : RoundedPowerWriterModel.ProviderCorrespondence)
    (same : SameExtractedWriter) :
    OperationExecutionTarget feelite.eval.numeric.finish_integer_power
      feelite.feelite_decnum.rounded_power.fixed_integer_power_stage :=
  execution_of_prepare_and_drive (BoundaryPowerProof.holds integers exponents lib)
    (drive_holds_with_writer_provider kernel std domain stageStd rpos trim divide provider same)

#print axioms drive_holds_with_writer_provider
#print axioms operation_holds_with_writer_provider

end Feelite.PowerOperation
