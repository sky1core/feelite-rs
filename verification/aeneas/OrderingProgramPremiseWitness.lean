import ProgramStart
import OrderingProgram
import OrderingStored

namespace Feelite.OrderingProgramPremiseWitness

open Aeneas Aeneas.Std
open ProgramProof (WideSlotsTake takeModel)

theorem programTake_iff : ProgramProof.ProgramTake ↔
    ProgramProof.ProgramTakeFor ProgramExtract.core.mem.take := Iff.rfl

theorem slotsTake_iff : ProgramProof.SlotsTake ↔
    ProgramProof.SlotsTakeFor ProgramExtract.core.mem.take := Iff.rfl

def Satisfiable : Prop := ∃ take : WideSlotsTake, ProgramProof.ProgramTakeFor take ∧ ProgramProof.SlotsTakeFor take

theorem satisfiable : Satisfiable := ⟨takeModel, rfl, fun _ => rfl⟩

open RestatementView
open feelite.number (WideNumber)

def WideReadsFor (read : Pointer → Result WideNumber) : Prop :=
  ∀ p : Pointer, read p = .ok p.val
def WideCopyValueFor (copy : Pointer → Result Pointer) : Prop :=
  ∀ p q, copy p = .ok q → q = p
def CloneReturnsFor (copy : Pointer → Result Pointer) (p : Pointer) : Prop :=
  ∃ q, copy p = .ok q

abbrev ArcCopy := ∀ {α : Type},
  PrepareInputExtract.alloc.rcs.arc.Arc α → Result (PrepareInputExtract.alloc.rcs.arc.Arc α)

def ArcCloneFor (clone : ArcCopy) : Prop :=
  ∀ {α : Type} (a : PrepareInputExtract.alloc.rcs.arc.Arc α), clone a = .ok a

theorem wideReads_iff : WideReads ↔ WideReadsFor deref := Iff.rfl
theorem wideCopyValue_iff : WideCopyValue ↔ WideCopyValueFor cloneWide := Iff.rfl
theorem cloneReturns_iff (p : Pointer) : CloneReturns p ↔ CloneReturnsFor cloneWide p := Iff.rfl
theorem arcClone_iff : PrepareInput.ArcClone ↔ ArcCloneFor
    (fun a => PrepareInputExtract.alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone
      PrepareInputExtract.alloc.alloc.Global.Insts.CoreAllocAllocatorClone a) := Iff.rfl

def RegisteredSatisfiable : Prop :=
  ∃ (take : WideSlotsTake) (read : Pointer → Result WideNumber)
    (copy : Pointer → Result Pointer) (clone : ArcCopy),
    ProgramProof.ProgramTakeFor take ∧ ProgramProof.SlotsTakeFor take ∧ WideReadsFor read ∧
      WideCopyValueFor copy ∧ (∀ p, CloneReturnsFor copy p) ∧ ArcCloneFor clone

theorem registeredSatisfiable : RegisteredSatisfiable :=
  ⟨takeModel, fun p => .ok p.val, fun p => .ok p, fun a => .ok a,
    rfl, fun _ => rfl, fun _ => rfl, fun _ _ h => (Result.ok_injective h).symm,
    fun p => ⟨p, rfl⟩, fun _ => rfl⟩

#print axioms programTake_iff
#print axioms slotsTake_iff
#print axioms satisfiable
#print axioms wideReads_iff
#print axioms wideCopyValue_iff
#print axioms cloneReturns_iff
#print axioms arcClone_iff
#print axioms registeredSatisfiable

end Feelite.OrderingProgramPremiseWitness
