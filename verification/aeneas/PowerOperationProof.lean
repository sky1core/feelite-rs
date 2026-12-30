import PowerOperationSpec
import RoundedPowerDriverProof
import BoundaryPowerProof

namespace Feelite.PowerOperation

open BoundaryCallerPremises feelite.Feelite
open RoundedPowerDriver (KernelStage StageBound CoreUnits drive_holds)

theorem operation_holds (integers : feelite.Feelite.IntegerProjectionPremises.Contracts) (exponents : ExponentContracts)
    (lib : BoundaryFinalStatementTypes.PowerLibraryContracts)
    (kernel : KernelStage) (bound : StageBound) (std : CoreUnits)
    (domain : PublicClassificationPremises.Contracts ∧ PublicClassificationSpec.I64ToI32Contract) :
    OperationExecutionTarget feelite.eval.numeric.finish_integer_power
      feelite.feelite_decnum.rounded_power.fixed_integer_power_stage :=
  execution_of_prepare_and_drive (BoundaryPowerProof.holds integers exponents lib)
    (drive_holds kernel bound std domain)

#print axioms operation_holds

end Feelite.PowerOperation
