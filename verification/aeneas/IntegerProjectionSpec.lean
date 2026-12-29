import DecnumIntegerProbe
import NumberProbe
import Mathlib.Data.Rat.Floor

namespace Feelite.IntegerProjectionSpec

open Aeneas.Std
open feelite_decnum (Uint256)
open feelite_decnum.fixed_index (FixedI64 IntegerParity)

abbrev FixedExactDecimal := feelite.feelite_decnum.fixed_exact.normalized.FixedExactDecimal

noncomputable def operand (d : FixedExactDecimal) :
    Result feelite_decnum.fixed_exact.normalized.ExactDecimalRef :=
  feelite_decnum.fixed_exact.normalized.ExactDecimalRef.from_wide
    d.coefficient d.exponent d.negative

def coefficientValue (coefficient : Uint256) : Nat :=
  coefficient.val.foldr (fun word higher => word.val + 2 ^ 64 * higher) 0

def exactValue (x : FixedExactDecimal) : ℚ :=
  let coefficient : Int := coefficientValue x.coefficient
  let signed := if x.negative then -coefficient else coefficient
  let exponent := x.exponent.val
  ((signed : ℚ) * (10 : ℚ) ^ exponent.toNat) / (10 : ℚ) ^ (-exponent).toNat

def requiredFixedI64 (x : FixedExactDecimal) : FixedI64 :=
  let value := exactValue x
  if value.den ≠ 1 then .Fractional
  else if fits : -(2 ^ 63 : Int) ≤ value.num ∧ value.num < (2 ^ 63 : Int) then
    .Integer (I64.ofIntCore value.num fits)
  else .Range

def requiredIntegerParity (x : FixedExactDecimal) : IntegerParity :=
  let value := exactValue x
  if value.den ≠ 1 then .Fractional
  else if value.num % 2 = 0 then .Even
  else .Odd

end Feelite.IntegerProjectionSpec
