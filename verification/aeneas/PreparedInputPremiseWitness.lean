import PreparedInputCalls

namespace Feelite.PreparedInputPremiseWitness

open Aeneas Aeneas.Std

abbrev ArcCopy := ∀ {α : Type}, PrepareInputExtract.alloc.rcs.arc.Arc α → Result (PrepareInputExtract.alloc.rcs.arc.Arc α)

def ArcCloneFor (clone : ArcCopy) : Prop :=
  ∀ {α : Type} (a : PrepareInputExtract.alloc.rcs.arc.Arc α), clone a = .ok a

theorem arcClone_iff : PrepareInput.ArcClone ↔ ArcCloneFor
    (fun a => PrepareInputExtract.alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone
      PrepareInputExtract.alloc.alloc.Global.Insts.CoreAllocAllocatorClone a) := Iff.rfl

def Satisfiable : Prop := ∃ clone : ArcCopy, ArcCloneFor clone

def cloneModel : ArcCopy := fun a => .ok a

theorem satisfiable : Satisfiable := ⟨cloneModel, fun _ => rfl⟩

#print axioms arcClone_iff
#print axioms satisfiable

end Feelite.PreparedInputPremiseWitness
