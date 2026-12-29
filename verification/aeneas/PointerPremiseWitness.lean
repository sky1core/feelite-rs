import RestatementView

namespace Feelite.PointerPremiseWitness

open Aeneas.Std RestatementView
open feelite.number (WideNumber)

def read (p : Pointer) : Result WideNumber := .ok p.val

def create (w : WideNumber) : Result Pointer := .ok ⟨w⟩

def copy (p : Pointer) : Result Pointer := .ok p

def reuse (p : Pointer) : Result (Option WideNumber × (Option WideNumber → Pointer)) :=
  .ok (some p.val, fun
    | some w => ⟨w⟩
    | none => p)

def allocate (p : Pointer) : Result (Option WideNumber × (Option WideNumber → Pointer)) :=
  .ok (none, fun _ => p)

def Satisfies
    (get : Pointer → Result (Option WideNumber × (Option WideNumber → Pointer))) : Prop :=
  (∀ p, read p = .ok p.val) ∧
  (∀ p q, copy p = .ok q → q = p) ∧
  (∀ w a, create w = .ok a → a = ⟨w⟩) ∧
  (∀ p, ∃ out, get p = .ok out ∧
    ∀ w back, out = (some w, back) → w = p.val ∧ ∀ w', back (some w') = ⟨w'⟩) ∧
  (∀ w, ∃ a, create w = .ok a) ∧
  (∀ p, ∃ q, copy p = .ok q)

def JointlySatisfiable : Prop := Satisfies reuse ∧ Satisfies allocate

end Feelite.PointerPremiseWitness
