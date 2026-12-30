import ProgramStart
import PointerPremiseWitness

namespace Feelite.ProgramPremiseWitness

open Aeneas Aeneas.Std
open ProgramProof (WideSlotsTake takeModel)
open ProgramExtract.number (WideSlots)

theorem programTake_iff : ProgramProof.ProgramTake ↔
    ProgramProof.ProgramTakeFor ProgramExtract.core.mem.take := Iff.rfl

def Satisfiable : Prop := ∃ take : WideSlotsTake, ProgramProof.ProgramTakeFor take

theorem satisfiable : Satisfiable := ⟨takeModel, rfl⟩

open RestatementView
open feelite.number (WideNumber)

abbrev ReadWide := Pointer → Result WideNumber
abbrev CopyWide := Pointer → Result Pointer
abbrev NewWide := WideNumber → Result Pointer
abbrev GetMut := Pointer → Result (Option WideNumber × (Option WideNumber → Pointer))
def WideReadsFor (read : ReadWide) : Prop := ∀ p : Pointer, read p = .ok p.val
def WideCopyValueFor (copy : CopyWide) : Prop := ∀ p q, copy p = .ok q → q = p
def WideNewValueFor (create : NewWide) : Prop := ∀ w a, create w = .ok a → a = ⟨w⟩
def WideGetMutFor (get : GetMut) : Prop := ∀ p, ∃ out, get p = .ok out ∧
  ∀ w back, out = (some w, back) → w = p.val ∧ ∀ w', back (some w') = ⟨w'⟩
def StoreValueFor (get : GetMut) (create : NewWide) (copy : CopyWide) : Prop :=
  WideGetMutFor get ∧ WideNewValueFor create ∧ WideCopyValueFor copy

def CloneReturnsFor (copy : CopyWide) (p : Pointer) : Prop := ∃ q, copy p = .ok q
def NewReturnsFor (create : NewWide) (w : WideNumber) : Prop := ∃ a, create w = .ok a
def ReusableFor (get : GetMut) (slots : WideSlots) : Prop :=
  let cycle := slots.slots.val.drop slots.next.val ++ slots.slots.val.take slots.next.val
  ∃ (i : Nat) (p : Pointer) (w : WideNumber) (back : Option WideNumber → Pointer),
    cycle[i]? = some (some p) ∧
    (∀ j < i, ∃ q, cycle[j]? = some (some q)) ∧ get p = .ok (some w, back)

def StoreReturnsAtFor (get : GetMut) (create : NewWide) (copy : CopyWide)
    (s : WideSlots) (w : WideNumber) : Prop :=
  CloneReturnsFor copy ⟨w⟩ ∧ (¬ ReusableFor get s → NewReturnsFor create w)

theorem wideReads_iff : WideReads ↔ WideReadsFor deref := Iff.rfl
theorem wideCopyValue_iff : WideCopyValue ↔ WideCopyValueFor cloneWide := Iff.rfl
theorem wideNewValue_iff : WideNewValue ↔ WideNewValueFor newWide := Iff.rfl
theorem wideGetMut_iff : WideGetMut ↔ WideGetMutFor getMut := Iff.rfl
theorem storeValue_iff : StoreValue ↔ StoreValueFor getMut newWide cloneWide := Iff.rfl
theorem cloneReturns_iff (p : Pointer) : CloneReturns p ↔ CloneReturnsFor cloneWide p := Iff.rfl
theorem newReturns_iff (w : WideNumber) : NewReturns w ↔ NewReturnsFor newWide w := Iff.rfl
theorem reusable_iff (s : WideSlots) : Reusable s ↔ ReusableFor getMut s := Iff.rfl
theorem storeReturnsAt_iff (s : WideSlots) (w : WideNumber) :
    StoreReturnsAt s w ↔ StoreReturnsAtFor getMut newWide cloneWide s w := Iff.rfl

def RegisteredSatisfiable : Prop :=
  ∃ (take : WideSlotsTake) (read : ReadWide) (get : GetMut) (create : NewWide) (copy : CopyWide),
    ProgramProof.ProgramTakeFor take ∧ WideReadsFor read ∧ StoreValueFor get create copy ∧
      (∀ slots w, StoreReturnsAtFor get create copy slots w)

theorem registeredSatisfiable : RegisteredSatisfiable := by
  refine ⟨takeModel, PointerPremiseWitness.read, PointerPremiseWitness.reuse,
    PointerPremiseWitness.create, PointerPremiseWitness.copy, rfl, fun _ => rfl, ?_, ?_⟩
  · refine ⟨?_, fun _ _ h => (Result.ok_injective h).symm,
      fun _ _ h => (Result.ok_injective h).symm⟩
    intro p
    refine ⟨_, rfl, ?_⟩
    intro w back h
    cases h
    exact ⟨rfl, fun _ => rfl⟩
  · intro _ w
    exact ⟨⟨⟨w⟩, rfl⟩, fun _ => ⟨⟨w⟩, rfl⟩⟩

#print axioms programTake_iff
#print axioms satisfiable
#print axioms wideReads_iff
#print axioms wideCopyValue_iff
#print axioms wideNewValue_iff
#print axioms wideGetMut_iff
#print axioms storeValue_iff
#print axioms cloneReturns_iff
#print axioms newReturns_iff
#print axioms reusable_iff
#print axioms storeReturnsAt_iff
#print axioms registeredSatisfiable

end Feelite.ProgramPremiseWitness
