import IntervalLinearProgram
import ProgramPremiseWitness

namespace Feelite.IntervalPremiseWitness

open Aeneas Aeneas.Std

def UnsignedAbsFor (f : I64 → Result U64) : Prop :=
  ∀ v : I64, ∃ m : U64, f v = .ok m ∧ m.val = v.val.natAbs

theorem unsignedAbs_iff :
    BoundaryCallerPremises.UnsignedAbsPremise feelite.core.num.I64.unsigned_abs ↔
      UnsignedAbsFor feelite.core.num.I64.unsigned_abs := Iff.rfl

def absModel (v : I64) : Result U64 :=
  .ok (U64.ofNatCore v.val.natAbs (by scalar_tac))

def Satisfiable : Prop :=
  ∃ abs : I64 → Result U64, ProgramPremiseWitness.RegisteredSatisfiable ∧ UnsignedAbsFor abs

theorem satisfiable : Satisfiable :=
  ⟨absModel, ProgramPremiseWitness.registeredSatisfiable, fun _ => ⟨_, rfl, rfl⟩⟩

#print axioms unsignedAbs_iff
#print axioms satisfiable

end Feelite.IntervalPremiseWitness
