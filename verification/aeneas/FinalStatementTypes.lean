import NumberCompareTarget
import NumberContractDefinitions

namespace Feelite.FinalStatementTypes

def numberCompare : Prop :=
  Feelite.NumberMagnitude.Contracts → Feelite.NumberCompareTarget.Target

def numberPremisesJointlySatisfiable : Prop :=
  ∃ (fi : Feelite.ExactComparisonPremiseModels.IntrinsicFn)
    (ff : Feelite.ExactComparisonPremiseModels.FirstMutFn.{0}) (fc : Feelite.ExactComparisonPremiseModels.IteratorCmpFn)
    (fo : Feelite.ExactComparisonPremiseModels.ReferenceOrdFn)
    (fa : Feelite.ExactComparisonPremiseModels.AbsDiffFn) (fr : Feelite.ExactComparisonPremiseModels.RPositionFn),
    Feelite.NumberMagnitude.ContractsFor fi ff fc fo fa fr

end Feelite.FinalStatementTypes
