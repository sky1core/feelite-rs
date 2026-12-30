import FinalStatementTypes
import NumberComparison
import NumberContracts

theorem Feelite.FinalStatements.numberCompare : Feelite.FinalStatementTypes.numberCompare :=
  @Feelite.NumberComparison.number_compare_correct

theorem Feelite.FinalStatements.numberPremisesJointlySatisfiable :
    Feelite.FinalStatementTypes.numberPremisesJointlySatisfiable :=
  @Feelite.NumberMagnitude.number_premises_jointly_satisfiable
