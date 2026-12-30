import PowerOperationProof
import RoundedPowerStageBoundProof

namespace Feelite.PowerOperation

open BoundaryCallerPremises feelite.Feelite
open RoundedPowerDriver (KernelStage CoreUnits DriveTarget drive_holds)
open RoundedPowerStageBoundProof (CoreContracts)
open RoundedPowerStageBoundDigits (RPositionFor extractedRightmost)
open RoundedPowerStageBoundDigitWriter (WriterResult)

theorem drive_holds_with_extracted_stage_bound (kernel : KernelStage) (std : CoreUnits)
    (domain : PublicClassificationPremises.Contracts ∧ PublicClassificationSpec.I64ToI32Contract) (stageStd : CoreContracts)
    (rpos : RPositionFor extractedRightmost)
    (writer : WriterResult feelite.feelite_decnum.fixed_decimal_coefficient.coefficient_into_decimal) :
    DriveTarget :=
  drive_holds kernel (RoundedPowerStageBoundProof.stage_bound_holds stageStd rpos writer) std domain

theorem operation_holds_with_extracted_stage_bound (integers : feelite.Feelite.IntegerProjectionPremises.Contracts)
    (exponents : ExponentContracts) (lib : BoundaryFinalStatementTypes.PowerLibraryContracts)
    (kernel : KernelStage)
    (std : CoreUnits) (domain : PublicClassificationPremises.Contracts ∧ PublicClassificationSpec.I64ToI32Contract) (stageStd : CoreContracts)
    (rpos : RPositionFor extractedRightmost)
    (writer : WriterResult feelite.feelite_decnum.fixed_decimal_coefficient.coefficient_into_decimal) :
    OperationExecutionTarget feelite.eval.numeric.finish_integer_power
      feelite.feelite_decnum.rounded_power.fixed_integer_power_stage :=
  operation_holds integers exponents lib kernel
    (RoundedPowerStageBoundProof.stage_bound_holds stageStd rpos writer) std domain

#print axioms drive_holds_with_extracted_stage_bound
#print axioms operation_holds_with_extracted_stage_bound

end Feelite.PowerOperation
