import DecimalContext
import DecimalEvaluation

namespace Feelite.DecimalProgramPremiseWitness

open Aeneas Aeneas.Std
open ProgramProof (WideSlotsTake takeModel)

theorem slotsTake_iff : ProgramProof.SlotsTake ↔
    ProgramProof.SlotsTakeFor ProgramExtract.core.mem.take := Iff.rfl

open RestatementView
open feelite.number (WideNumber)

def WideReadsFor (read : Pointer → Result WideNumber) : Prop :=
  ∀ p : Pointer, read p = .ok p.val

def WideCopyValueFor (copy : Pointer → Result Pointer) : Prop :=
  ∀ p q, copy p = .ok q → q = p

abbrev ArcCopy := ∀ {α : Type},
  PrepareInputExtract.alloc.rcs.arc.Arc α → Result (PrepareInputExtract.alloc.rcs.arc.Arc α)

def ArcCloneFor (clone : ArcCopy) : Prop :=
  ∀ {α : Type} (a : PrepareInputExtract.alloc.rcs.arc.Arc α), clone a = .ok a

theorem wideReads_iff : WideReads ↔ WideReadsFor deref := Iff.rfl
theorem wideCopyValue_iff : WideCopyValue ↔ WideCopyValueFor cloneWide := Iff.rfl
theorem arcClone_iff : PrepareInput.ArcClone ↔ ArcCloneFor
    (fun a => PrepareInputExtract.alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone
      PrepareInputExtract.alloc.alloc.Global.Insts.CoreAllocAllocatorClone a) := Iff.rfl

def ContextSatisfiable : Prop :=
  ∃ (take : WideSlotsTake) (read : Pointer → Result WideNumber) (copy : Pointer → Result Pointer),
    ProgramProof.SlotsTakeFor take ∧ WideReadsFor read ∧ WideCopyValueFor copy

theorem contextSatisfiable : ContextSatisfiable :=
  ⟨takeModel, fun p => .ok p.val, fun p => .ok p,
    fun _ => rfl, fun _ => rfl, fun _ _ h => (Result.ok_injective h).symm⟩

def EvaluationSatisfiable : Prop :=
  ∃ (take : WideSlotsTake) (clone : ArcCopy), ProgramProof.SlotsTakeFor take ∧ ArcCloneFor clone

theorem evaluationSatisfiable : EvaluationSatisfiable :=
  ⟨takeModel, fun a => .ok a, fun _ => rfl, fun _ => rfl⟩

#print axioms slotsTake_iff
#print axioms wideReads_iff
#print axioms wideCopyValue_iff
#print axioms arcClone_iff
#print axioms contextSatisfiable
#print axioms evaluationSatisfiable

end Feelite.DecimalProgramPremiseWitness
