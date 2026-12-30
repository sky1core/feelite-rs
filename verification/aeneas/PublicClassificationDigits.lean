import PublicClassificationFinalStatementTypes

namespace Feelite.PublicClassificationProof

open Aeneas.Std
open PublicClassificationSpec

def outside (limit : Nat) (digits : DecimalDigits) : Prop :=
  (digits.isZero = false ∧
    (digits.orderOfMagnitude < -(limit : Int) ∨ (limit : Int) ≤ digits.orderOfMagnitude)) ∨
  limit < digits.integerDigits

def within (limit : Nat) (digits : DecimalDigits) : Prop :=
  ¬ outside limit digits ∧ ¬ limit < digits.fractionalDigits ∧ ¬ limit < digits.significantDigits

def checked (limit : Nat) (digits : DecimalDigits) : Classification → Prop
  | .Ok () => within limit digits
  | .Err .Overflow => ¬ within limit digits
  | .Err .FractionalPrecision => limit < digits.fractionalDigits
  | .Err .Precision => limit < digits.significantDigits

theorem checked_public {c : Nat} {e : Int} {r : Classification}
    (h : checked 38 (decimalDigits c e) r) : allowedResult c e r := by
  rcases r with ⟨⟨⟩⟩ | ⟨_ | _ | _⟩ <;> exact h

theorem checked_ok {limit : Nat} {d : DecimalDigits} {r : Classification} (h : checked limit d r) :
    r = .Ok () ↔ within limit d := by
  cases r with
  | Ok u => cases u; exact ⟨fun _ => h, fun _ => rfl⟩
  | Err err =>
    refine ⟨(fun q => by cases q), fun valid => ?_⟩
    cases err with
    | Overflow => exact False.elim (h valid)
    | FractionalPrecision => exact False.elim (valid.2.1 h)
    | Precision => exact False.elim (valid.2.2 h)

end Feelite.PublicClassificationProof
