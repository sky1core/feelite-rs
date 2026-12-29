import LinearExpLogEvaluation
import StoragePremiseWitness
import CProgramPremiseWitness
import MeanScratchPremiseWitness

namespace Feelite.ScalarCallPremiseWitness

def Satisfiable : Prop :=
  StoragePremiseWitness.Satisfiable ∧ CProgramPremiseWitness.Satisfiable ∧
    MeanScratchPremiseWitness.Satisfiable

theorem satisfiable : Satisfiable :=
  ⟨StoragePremiseWitness.satisfiable, CProgramPremiseWitness.satisfiable,
    MeanScratchPremiseWitness.satisfiable⟩

#print axioms satisfiable

end Feelite.ScalarCallPremiseWitness
