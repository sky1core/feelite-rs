import DivisionCorePremises
import DivisionSpecIndependent

namespace Feelite.DivisionFinalStatementTypes

open Feelite.DivisionSpec
open Feelite.DivisionCorePremises (Contracts)

def divideFixed : Prop := Contracts → DivisionSpecIndependent.TargetFor run
def divideFixedCohort : Prop := DecimalDivisionCohortStatement Contracts

example : divideFixed = (Contracts → DivisionSpecIndependent.TargetFor run) := rfl

example : divideFixedCohort = (Contracts → ∀ a a' b b' kind, InDomain kind →
    exactValue a = exactValue a' → exactValue b = exactValue b' → ∃ result result',
      run a b kind = .ok result ∧ run a' b' kind = .ok result' ∧
      result = result') := rfl

#print axioms DivisionSpecIndependent.TargetFor
#print axioms CohortTarget
#print axioms DecimalDivisionCohortStatement
#print axioms divideFixed
#print axioms divideFixedCohort

end Feelite.DivisionFinalStatementTypes
