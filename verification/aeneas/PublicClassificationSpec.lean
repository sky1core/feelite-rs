import RestatementView
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Rat.Defs

namespace Feelite.PublicClassificationSpec

open RestatementView
open feelite.number (WideSlots Number)

open Aeneas.Std (I32 I64 Result)
open feelite.feelite_decnum (Uint256)

abbrev FixedExactDecimal := feelite.feelite_decnum.fixed_exact.normalized.FixedExactDecimal
abbrev DigitDomain := feelite.number.render_segments.DigitDomain
abbrev Classification := Aeneas.Std.core.result.Result Unit DigitDomain

def coefficientValue (coefficient : Uint256) : Nat :=
  coefficient.val.foldr (fun word higher => word.val + 2 ^ 64 * higher) 0

def exactValue (coefficient : Nat) (exponent : Int) (negative : Bool) : ℚ :=
  let signed : Int := if negative then -(coefficient : Int) else coefficient
  (signed : ℚ) * (10 : ℚ) ^ exponent.toNat / (10 : ℚ) ^ (-exponent).toNat

def valueOf (input : FixedExactDecimal) : ℚ :=
  exactValue (coefficientValue input.coefficient) input.exponent.val input.negative

structure DecimalDigits where
  isZero : Bool
  orderOfMagnitude : Int
  significantDigits : Nat
  integerDigits : Nat
  fractionalDigits : Nat

def decimalDigits (coefficient : Nat) (exponent : Int) : DecimalDigits :=
  if coefficient = 0 then ⟨true, 0, 1, 1, 0⟩
  else
    let digits := Nat.digits 10 coefficient
    let significant := (digits.dropWhile (· == 0)).length
    let normalizedExponent := exponent + (digits.length - significant : Nat)
    let decimalPoint := (significant : Int) + normalizedExponent
    ⟨false, decimalPoint - 1, significant, max 1 decimalPoint.toNat,
      (-normalizedExponent).toNat⟩

def rangeViolation (digits : DecimalDigits) : Prop :=
  (digits.isZero = false ∧
    (digits.orderOfMagnitude < -38 ∨ 38 ≤ digits.orderOfMagnitude)) ∨
  38 < digits.integerDigits

def fractionalViolation (digits : DecimalDigits) : Prop :=
  38 < digits.fractionalDigits

def significantViolation (digits : DecimalDigits) : Prop :=
  38 < digits.significantDigits

def publishable (digits : DecimalDigits) : Prop :=
  ¬ rangeViolation digits ∧ ¬ fractionalViolation digits ∧ ¬ significantViolation digits

def allowedResult (coefficient : Nat) (exponent : Int) (result : Classification) : Prop :=
  let digits := decimalDigits coefficient exponent
  match result with
  | .Ok () => publishable digits
  | .Err .Overflow => ¬ publishable digits
  | .Err .FractionalPrecision => fractionalViolation digits
  | .Err .Precision => significantViolation digits

instance (coefficient : Nat) (exponent : Int) (result : Classification) :
    Decidable (allowedResult coefficient exponent result) := by
  rcases result with ⟨⟨⟩⟩ | ⟨error⟩
  · unfold allowedResult publishable rangeViolation fractionalViolation significantViolation
    infer_instance
  · cases error <;>
      unfold allowedResult publishable rangeViolation fractionalViolation significantViolation <;>
      infer_instance

def ClassifyNumberTarget (kernel : Uint256 → I64 → Result Classification) : Prop :=
  ∀ coefficient exponent, ∃ classification,
    allowedResult (coefficientValue coefficient) exponent.val classification ∧
    kernel coefficient exponent = .ok classification

def I64ToI32Contract : Prop :=
  ∀ e : I64,
    let fits := -(2 ^ 31 : Int) ≤ e.val ∧ e.val < 2 ^ 31
    (fits →
      ∃ x : I32, feelite.I32.Insts.CoreConvertTryFromI64TryFromIntError.try_from e = .ok (.Ok x) ∧
        x.val = e.val) ∧
    (¬ fits →
      ∃ err, feelite.I32.Insts.CoreConvertTryFromI64TryFromIntError.try_from e = .ok (.Err err))

def FromExactTarget (kernel : WideSlots → FixedExactDecimal → Result (Number × WideSlots)) : Prop :=
  ∀ slots input, ValidSlots slots →
    withSlots (kernel slots input) fun output =>
      let v := stored output
      valueOf v.1 = valueOf input ∧
        allowedResult (coefficientValue input.coefficient) input.exponent.val v.2

end Feelite.PublicClassificationSpec
