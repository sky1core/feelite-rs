import QuantizeProbe
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs

namespace Feelite.DecimalQuantizationSpec

open Aeneas.Std (Array I64 Result)
open feelite_decnum
open feelite_decnum.fixed_exact.normalized (ExactDecimal ExactDecimalRef FixedExactDecimal)
open feelite_decnum.quantize (RoundingMode)

def coefficientValue (coefficient : Uint256) : Nat :=
  coefficient.val.foldr (fun word higher => word.val + 2 ^ 64 * higher) 0

def exactValue (coefficient : Nat) (exponent : Int) (negative : Bool) : ℚ :=
  if coefficient = 0 then 0
  else
    let signed : Int := if negative then -(coefficient : Int) else coefficient
    (signed : ℚ) * (10 : ℚ) ^ exponent.toNat / (10 : ℚ) ^ (-exponent).toNat

def selectMagnitude (mode : RoundingMode) (negative : Bool) (lower : Nat)
    (hasRemainder : Bool) (half : Ordering) : Nat :=
  if !hasRemainder then lower
  else
    let increase : Bool :=
      match mode with
      | .HalfEven => half == .gt || (half == .eq && lower % 2 == 1)
      | .HalfUp => half != .lt
      | .HalfDown => half == .gt
      | .AwayFromZero => true
      | .TowardZero => false
      | .Floor => negative
      | .Ceil => !negative
    if increase then lower + 1 else lower

def roundedUnits (mode : RoundingMode) (negative : Bool) (numerator : Nat)
    (denominator : Nat) (_positive : 0 < denominator) : Nat :=
  let remainder := numerator % denominator
  selectMagnitude mode negative (numerator / denominator) (remainder != 0)
    (compare (2 * remainder) denominator)

def requiredResult (coefficient : Nat) (source target : Int)
    (mode : RoundingMode) (negative : Bool) : ℚ :=
  if coefficient = 0 then 0
  else if target ≤ source then exactValue coefficient source negative
  else
    let gap := (target - source).toNat
    let units :=
      if Nat.log 10 coefficient + 1 < gap then
        selectMagnitude mode negative 0 true .lt
      else
        roundedUnits mode negative coefficient (10 ^ gap) (Nat.pow_pos (by decide))
    exactValue units target negative

def InDomain (target : I64) : Prop :=
  -6176 ≤ target.val ∧ target.val ≤ 6111

def toFixed : ExactDecimal → FixedExactDecimal
  | .Narrow n =>
    { coefficient := Array.make 4#usize
        [⟨BitVec.ofNat 64 (n.coefficient.val % 2^64)⟩,
         ⟨BitVec.ofNat 64 (n.coefficient.val / 2^64)⟩, 0#u64, 0#u64]
      exponent := n.exponent
      negative := n.negative }
  | .Wide d => d

noncomputable def operand (d : FixedExactDecimal) : Result ExactDecimalRef :=
  ExactDecimalRef.from_wide d.coefficient d.exponent d.negative

abbrev Kernel := FixedExactDecimal → I64 → RoundingMode → Result ExactDecimal

noncomputable def run : Kernel := fun input target mode => do
  let r ← operand input
  quantize.quantize_fixed r target mode

def OutputHasRequiredValue (input : FixedExactDecimal) (target : I64)
    (mode : RoundingMode) (stored : ExactDecimal) : Prop :=
  let actual := toFixed stored
  exactValue (coefficientValue actual.coefficient) actual.exponent.val actual.negative =
    requiredResult (coefficientValue input.coefficient) input.exponent.val target.val mode input.negative

def Target (kernel : Kernel) : Prop :=
  ∀ input target mode, InDomain target →
    ∃ stored, kernel input target mode = .ok stored ∧ OutputHasRequiredValue input target mode stored

end Feelite.DecimalQuantizationSpec
