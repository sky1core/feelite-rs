import ProgramStart
import CProgramEntry

namespace Feelite.CProgramPremiseWitness

open Aeneas Aeneas.Std
open ProgramProof (WideSlotsTake takeModel)

theorem programTake_iff : ProgramProof.ProgramTake ↔
    ProgramProof.ProgramTakeFor ProgramExtract.core.mem.take := Iff.rfl

theorem slotsTake_iff : ProgramProof.SlotsTake ↔
    ProgramProof.SlotsTakeFor ProgramExtract.core.mem.take := Iff.rfl

def Satisfiable : Prop := ∃ take : WideSlotsTake, ProgramProof.ProgramTakeFor take ∧ ProgramProof.SlotsTakeFor take

theorem satisfiable : Satisfiable := ⟨takeModel, rfl, fun _ => rfl⟩

#print axioms programTake_iff
#print axioms slotsTake_iff
#print axioms satisfiable

end Feelite.CProgramPremiseWitness
