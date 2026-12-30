import ProgramPower
import StoragePremiseWitness
import CProgramPremiseWitness
import SumGroupsJoin

namespace Feelite.PowerProgramPremiseWitness

open Aeneas Aeneas.Std

def AbsDiffFor (f : I64 → I64 → Result U64) : Prop :=
  ∀ a b, ∃ d, f a b = .ok d ∧ d.val = (a.val - b.val).natAbs

theorem stageAbsDiff_iff :
    ExactComparisonPremiseModels.AbsDiffPremise PowerStage.feelite_decnum.core.num.I64.abs_diff ↔
      AbsDiffFor PowerStage.feelite_decnum.core.num.I64.abs_diff := Iff.rfl

theorem boundaryAbsDiff_iff :
    ExactComparisonPremiseModels.AbsDiffPremise feelite.core.num.I64.abs_diff ↔
      AbsDiffFor feelite.core.num.I64.abs_diff := Iff.rfl

def Satisfiable : Prop :=
  ∃ (boundaryDiff stageDiff : I64 → I64 → Result U64),
    StoragePremiseWitness.Satisfiable ∧ CProgramPremiseWitness.Satisfiable ∧
      AbsDiffFor boundaryDiff ∧ AbsDiffFor stageDiff

theorem satisfiable : Satisfiable := by
  obtain ⟨⟨_, diff, _, _, holds, _⟩, _⟩ := SumGroups.satisfiable
  exact ⟨diff, diff, StoragePremiseWitness.satisfiable, CProgramPremiseWitness.satisfiable, holds, holds⟩

#print axioms stageAbsDiff_iff
#print axioms boundaryAbsDiff_iff
#print axioms satisfiable

end Feelite.PowerProgramPremiseWitness
