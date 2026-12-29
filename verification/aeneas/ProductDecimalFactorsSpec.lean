import DivisionCorePremises

namespace Feelite.ProductDecimalFactorsSpec

open Aeneas.Std (Result U32)
open feelite_decnum (Uint256)
open DivisionSpec (coefficientValue)
open DivisionCorePremises (DivWordFn DivWordPremise)

abbrev Factors := Uint256 × U32 × U32
abbrev Kernel := Uint256 → Result Factors

structure Exact (input : Uint256) (out : Factors) : Prop where
  positive : 0 < coefficientValue out.1
  odd : coefficientValue out.1 % 2 ≠ 0
  noFive : coefficientValue out.1 % 5 ≠ 0
  twos : out.2.1.val ≤ 255
  fives : out.2.2.val ≤ 255
  value : coefficientValue input =
    coefficientValue out.1 * 2 ^ out.2.1.val * 5 ^ out.2.2.val

def Split (kernel : Kernel) : Prop :=
  ∀ input, coefficientValue input ≠ 0 →
    ∃ out, kernel input = .ok out ∧ Exact input out

def residual (rows : List Factors) : Nat :=
  (rows.map fun r => coefficientValue r.1).prod

def twos (rows : List Factors) : Nat :=
  (rows.map fun r => r.2.1.val).sum

def fives (rows : List Factors) : Nat :=
  (rows.map fun r => r.2.2.val).sum

def stripped (rows : List Factors) : Nat :=
  residual rows * 2 ^ (twos rows - fives rows) * 5 ^ (fives rows - twos rows)

structure Product (inputs : List Uint256) (rows : List Factors) : Prop where
  value : (inputs.map coefficientValue).prod =
    stripped rows * 10 ^ min (twos rows) (fives rows)
  positive : 0 < stripped rows
  canonical : stripped rows % 10 ≠ 0
  prefixOverflow : ∀ front tail, rows = front ++ tail →
    2 ^ 256 ≤ residual front → 2 ^ 256 ≤ stripped rows
  excessOverflow : 255 < twos rows - fives rows ∨ 255 < fives rows - twos rows →
    2 ^ 256 ≤ stripped rows

def Products (kernel : Kernel) : Prop :=
  ∀ inputs : List Uint256, (∀ x ∈ inputs, coefficientValue x ≠ 0) →
    ∃ rows, List.Forall₂ (fun x r => kernel x = .ok r) inputs rows ∧ Product inputs rows

def Premise : Prop := DivWordPremise feelite_decnum.div_word.div_word_in_place
def Satisfiable : Prop := ∃ f : DivWordFn, DivWordPremise f

def SplitStatement : Prop :=
  Premise → Split feelite_decnum.fixed_exact.product.split_factors

def ProductStatement : Prop :=
  Premise → Products feelite_decnum.fixed_exact.product.split_factors

end Feelite.ProductDecimalFactorsSpec
