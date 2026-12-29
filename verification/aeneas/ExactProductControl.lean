import ExactProductCallees

namespace Feelite.ExactProductControl

open Aeneas Aeneas.Std Result
open feelite_decnum
open feelite_decnum.fixed_exact.normalized (ExactDecimal ExactDecimalRef FixedExactDecimal FixedExactError)

noncomputable section

abbrev Outcome := core.result.Result FixedExactDecimal FixedExactError

def anyZero : List FixedExactDecimal → Result Bool
  | [] => ok false
  | row :: rest => do
    let zero ← Uint256.is_zero row.coefficient
    if zero then ok true else anyZero rest

structure State where
  coefficient : Uint256
  exponent : I128
  negative : Bool
  twos : I128
  fives : I128

/-- The loop over the rows. `none` is the return of `Unrepresentable` from
inside the loop. -/
def accumulate (state : State) : List FixedExactDecimal → Result (Option State)
  | [] => ok (some state)
  | input :: rest => do
    let operand ← ExactDecimalRef.from_wide input.coefficient input.exponent input.negative
    let (words, place, sign) ← ExactDecimalRef.parts operand
    let exponent ← state.exponent + core.convert.num.FromI128I64.from place
    let negative := xor state.negative sign
    let (result, product) ←
      fixed_exact.product.FactoredProduct.Insts.Feelite_decnumFixed_exactProductProductWorkspace.multiply
        ⟨state.coefficient, state.twos, state.fives⟩ words
    match result with
    | .Ok () => accumulate ⟨product.coefficient, exponent, negative, product.twos, product.fives⟩ rest
    | .Err .Unrepresentable => ok none

/-- The loop over `0..excess`. `none` is the return of `Unrepresentable` from
inside the loop. -/
def restore (factor : U64) : Nat → Uint256 → Result (Option Uint256)
  | 0, coefficient => ok (some coefficient)
  | count + 1, coefficient => do
    let (next, fits) ← decimal_limb.Uint256.mul_word coefficient factor
    if fits then restore factor count next else ok none

private impl_def operands : core.iter.traits.iterator.Iterator (List FixedExactDecimal) ExactDecimalRef := {
  next := fun
    | [] => ok (none, [])
    | d :: rest => do
      let operand ← ExactDecimalRef.from_wide d.coefficient d.exponent d.negative
      ok (some operand, rest)
  enumerate := core.iter.traits.iterator.Iterator.enumerate.trait_default operands
}

def fixedProduct (first : FixedExactDecimal) (rest : List FixedExactDecimal) : Result Outcome := do
  let r ← fixed_exact.product.fixed_product operands { clone := ok } (first :: rest)
  match r with
  | .Ok d =>
    let value ← ExactDecimal.into_fixed d
    ok (.Ok value)
  | .Err e => ok (.Err e)

end

end Feelite.ExactProductControl
