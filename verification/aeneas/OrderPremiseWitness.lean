import OrderRestatementView

namespace Feelite.OrderPremiseWitness

open Aeneas Aeneas.Std OrderRestatementView
open feelite.number (WideNumber)

def WideReadsFor (deref : Pointer → Result WideNumber) : Prop :=
  ∀ p : Pointer, deref p = .ok p.val

theorem wideReads_iff : WideReads ↔ WideReadsFor deref := Iff.rfl

def Satisfiable : Prop := ∃ deref : Pointer → Result WideNumber, WideReadsFor deref

def derefModel : Pointer → Result WideNumber := fun p => .ok p.val

theorem satisfiable : Satisfiable := ⟨derefModel, fun _ => rfl⟩

#print axioms wideReads_iff
#print axioms satisfiable

end Feelite.OrderPremiseWitness
