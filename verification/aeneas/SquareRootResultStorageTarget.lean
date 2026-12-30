import DivisionProbe

namespace Feelite.SquareRootResultStorageSpec

open Aeneas Aeneas.Std
open feelite_decnum (Uint256)

abbrev FixedExactDecimal := feelite_decnum.fixed_exact.normalized.FixedExactDecimal
abbrev Stored := core.result.Result FixedExactDecimal feelite_decnum.fixed_sqrt.FixedSqrtError
abbrev Output := Stored
abbrev Kernel := alloc.vec.Vec U64 → Usize → I128 → Result Output

private def coefficientValue (coefficient : Uint256) : Nat :=
  coefficient.val.foldr (fun word higher => word.val + 2 ^ 64 * higher) 0

private def decimalValue (coefficient exponent : Int) : ℚ :=
  if coefficient = 0 then 0 else (coefficient : ℚ) * (10 : ℚ) ^ exponent

private def exactValue (stored : FixedExactDecimal) : ℚ :=
  let magnitude : Int := coefficientValue stored.coefficient
  decimalValue (if stored.negative then -magnitude else magnitude) stored.exponent.val

private def FitsI64 (e : Int) : Prop :=
  -(2 ^ 63 : Int) ≤ e ∧ e < (2 ^ 63 : Int)

private def FitsStorage (q : ℚ) : Prop :=
  ∃ c e : Int, c.natAbs < 2 ^ 256 ∧ FitsI64 e ∧ decimalValue c e = q

private def wordsValue (words : List U64) : Nat :=
  words.foldr (fun word higher => word.val + 2 ^ 64 * higher) 0

def Domain (e : Int) : Prop :=
  2 ^ 63 - 1 - (2 ^ 127 - 1) ≤ e

def Correct (value : ℚ) (stored : Stored) : Prop :=
  match stored with
  | .Ok x => exactValue x = value
  | .Err .CoefficientOverflow => ¬FitsStorage value

def Target (kernel : Kernel) : Prop :=
  ∀ (words : alloc.vec.Vec U64) (rootLen : Usize) (e : I128),
    rootLen.val ≤ words.val.length → Domain e.val →
    ∃ stored, kernel words rootLen e = .ok stored ∧
      Correct (decimalValue (wordsValue (words.val.take rootLen.val)) e.val) stored

end Feelite.SquareRootResultStorageSpec
