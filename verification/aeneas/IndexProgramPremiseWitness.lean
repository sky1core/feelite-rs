import IndexLinearExports
import ProgramPremiseWitness

namespace Feelite.IndexProgramPremiseWitness

open Aeneas Aeneas.Std RestatementView
open ProgramProof (WideSlotsTake takeModel)
open ProgramPremiseWitness (WideReadsFor WideCopyValueFor CloneReturnsFor)

theorem slotsTake_iff : ProgramProof.SlotsTake ↔
    ProgramProof.SlotsTakeFor ProgramExtract.core.mem.take := Iff.rfl

def UnsignedAbsFor (f : I64 → Result U64) : Prop :=
  ∀ v : I64, ∃ m : U64, f v = .ok m ∧ m.val = v.val.natAbs

theorem unsignedAbs_iff :
    BoundaryCallerPremises.UnsignedAbsPremise feelite.core.num.I64.unsigned_abs ↔
      UnsignedAbsFor feelite.core.num.I64.unsigned_abs := Iff.rfl

def absModel (v : I64) : Result U64 :=
  .ok (U64.ofNatCore v.val.natAbs (by scalar_tac))

abbrev SharedCopy := ∀ {T : Type},
  OperandCall.alloc.rcs.arc.Arc T → Result (OperandCall.alloc.rcs.arc.Arc T)

def SharedFor (copy : SharedCopy) : Prop :=
  ∀ {T : Type} (a : OperandCall.alloc.rcs.arc.Arc T), copy a = .ok a

theorem indexShared_iff :
    (∀ {T : Type} (a : OperandCall.alloc.rcs.arc.Arc T),
      StackExtract.alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone
        StackExtract.Global.Insts.CoreAllocAllocatorClone a = .ok a) ↔
    SharedFor (fun a => StackExtract.alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone
      StackExtract.Global.Insts.CoreAllocAllocatorClone a) := Iff.rfl

def Satisfiable : Prop :=
  ∃ (take : WideSlotsTake) (read : ProgramPremiseWitness.ReadWide) (copy : ProgramPremiseWitness.CopyWide)
    (abs : I64 → Result U64) (shared : SharedCopy), ProgramProof.SlotsTakeFor take ∧ WideReadsFor read ∧ WideCopyValueFor copy ∧
      (∀ p : Pointer, CloneReturnsFor copy p) ∧ UnsignedAbsFor abs ∧ SharedFor shared

theorem satisfiable : Satisfiable :=
  ⟨takeModel, PointerPremiseWitness.read, PointerPremiseWitness.copy, absModel, fun a => .ok a,
    fun _ => rfl, fun _ => rfl, fun _ _ h => (Result.ok_injective h).symm,
    fun p => ⟨p, rfl⟩, fun _ => ⟨_, rfl, rfl⟩, fun _ => rfl⟩

#print axioms slotsTake_iff
#print axioms unsignedAbs_iff
#print axioms indexShared_iff
#print axioms satisfiable

end Feelite.IndexProgramPremiseWitness
