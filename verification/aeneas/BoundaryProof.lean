import BoundaryFinalStatementTypes
import BoundaryArithmeticProof
import BoundaryDivisionProof
import BoundaryModuloProof
import BoundaryRoundProof
import BoundaryParityProof
import BoundaryOperatorProof
import BoundaryEndpointProof
import BoundaryExponentProof
import BoundaryScaleProof
import BoundaryPowerProof

namespace Feelite.BoundaryProof

theorem arithmetic_holds : BoundaryFinalStatementTypes.arithmetic := BoundaryArithmeticProof.holds
theorem division_holds : BoundaryFinalStatementTypes.division := BoundaryDivisionProof.holds
theorem modulo_holds : BoundaryFinalStatementTypes.modulo := BoundaryModuloProof.holds
theorem round_holds : BoundaryFinalStatementTypes.round := BoundaryRoundProof.holds
theorem parity_holds : BoundaryFinalStatementTypes.parity := BoundaryParityProof.holds
theorem operator_holds : BoundaryFinalStatementTypes.operator := BoundaryOperatorProof.holds
theorem endpoint_holds : BoundaryFinalStatementTypes.endpoint := BoundaryEndpointProof.holds
theorem exponent_holds : BoundaryFinalStatementTypes.exponent := BoundaryExponentProof.holds
theorem scale_holds : BoundaryFinalStatementTypes.scale := BoundaryScaleProof.holds
theorem power_holds : BoundaryFinalStatementTypes.power := BoundaryPowerProof.holds
theorem finish_holds : BoundaryFinalStatementTypes.finish := BoundaryPowerProof.finish_holds
theorem kind_holds : BoundaryFinalStatementTypes.kind := BoundaryPowerProof.kind_holds

#print axioms arithmetic_holds
#print axioms division_holds
#print axioms modulo_holds
#print axioms round_holds
#print axioms parity_holds
#print axioms operator_holds
#print axioms endpoint_holds
#print axioms exponent_holds
#print axioms scale_holds
#print axioms power_holds
#print axioms finish_holds
#print axioms kind_holds

end Feelite.BoundaryProof
