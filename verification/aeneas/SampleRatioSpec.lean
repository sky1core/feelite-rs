import SampleRatioScalingSpec
import ScaledRadicandSpec

namespace Feelite.SampleRatioSpec

open Aeneas Aeneas.Std
open DivisionCorePremises (wordsValue)
open DivisionSpec (exactValue decimalValue FitsStorage)
open SquareRootMidpointSpec (Nearest)
open SquareRootStorageDecisionSpec (FiniteRoot Candidates)
open RootOutcome (Outcome)
open feelite_decnum

/-- The result for a root whose square is `a / b` squared quanta of `10 ^ e`.
A root that is a finite decimal is rounded half-even to the quantum, and an
error means that the rounded value does not fit storage. Any other root yields
a multiple of the quantum within two quanta, and an error means that no such
multiple fits storage. -/
def Correct (a b : Nat) (e : Int) (out : Outcome) : Prop :=
  (FiniteRoot a b → ∃ k : Nat, Nearest a b k ∧
    match out with
    | .Ok y => exactValue y = decimalValue k e
    | .Err .CoefficientOverflow => ¬ FitsStorage (decimalValue k e)) ∧
  (¬ FiniteRoot a b → Candidates a b e out)

/-- Inputs: a scale of at most 38 places, an exponent that a nonzero numerator
keeps at or below twice the 76 digits of a stored value, and a numerator short
enough for the working buffers. -/
structure Inputs (words : Slice U64) (e : I128) (scale : DecimalScale) : Prop where
  scale : scale.val ≤ 38
  lower : -(2 ^ 64 : Int) ≤ e.val
  upper : wordsValue words.val ≠ 0 → e.val ≤ 152
  length : words.val.length * 128 ≤ Usize.max

end Feelite.SampleRatioSpec
