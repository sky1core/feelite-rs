import NumberConstructionProof
import CoreDivision

namespace Feelite.SignPadding

open feelite.Feelite

def Statement : Prop :=
  CoreDivision.PaddingCalls → NumberConstructionFinalStatementTypes.SignsTarget

theorem signs : Statement :=
  fun c => NumberConstructionProof.signs_holds c.contracts

end Feelite.SignPadding

#print axioms Feelite.SignPadding.signs
