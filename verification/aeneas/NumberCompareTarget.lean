import OrderRestatementView
import Spec

namespace Feelite.NumberCompareTarget

open Aeneas.Std OrderRestatementView feelite.number
open feelite.feelite_decnum.fixed_exact.normalized

private def coefficientRadix : Nat := 2 ^ 64

def coefficientValue (words : List U64) : Nat :=
  words.foldr (fun word rest => word.val + coefficientRadix * rest) 0

private theorem coefficientValue_lt (words : List U64) :
    coefficientValue words < coefficientRadix ^ words.length := by
  induction words with
  | nil => decide
  | cons word words ih =>
    simp only [coefficientValue, List.foldr_cons, List.length_cons, pow_succ] at *
    rw [Nat.mul_comm (coefficientRadix ^ words.length)]
    have hw := U64.le_max word
    change List.foldr _ 0 words < coefficientRadix ^ words.length at ih
    change word.val + 18446744073709551616 * List.foldr _ 0 words <
      18446744073709551616 * coefficientRadix ^ words.length
    omega

def toStored (d : FixedExactDecimal) (stored : ExactComparisonSpec.Stored) : Prop :=
  stored.coefficient = coefficientValue d.coefficient.val ∧
    stored.exponent = d.exponent.val ∧ stored.negative = d.negative

def numeratorAt (quantum : Int) (d : FixedExactDecimal) : Int :=
  let c : Int := coefficientValue d.coefficient.val
  (if d.negative then -c else c) * (10 : Int) ^ (d.exponent.val - quantum).toNat

def expectedSign (a b : FixedExactDecimal) : Int :=
  let q := min a.exponent.val b.exponent.val
  Int.sign (numeratorAt q a - numeratorAt q b)

def Target : Prop :=
  ∀ a b, (¬ (IsNarrow a ∧ IsNarrow b) → WideReads) →
    ∃ out : I8, Number.compare a b = .ok out ∧
      out.val = expectedSign (stored a).1 (stored b).1

#print axioms coefficientValue_lt
#print axioms toStored
#print axioms expectedSign
#print axioms Target

end Feelite.NumberCompareTarget
