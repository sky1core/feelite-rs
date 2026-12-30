import DecimalQuantizationSpec
import DecimalQuantizationPremises

namespace Feelite.DecimalQuantizationFinalStatementTypes

def quantizeFixed : Prop :=
  DecimalQuantizationPremises.Contracts → DecimalQuantizationSpec.Target DecimalQuantizationSpec.run

#print axioms quantizeFixed

end Feelite.DecimalQuantizationFinalStatementTypes
