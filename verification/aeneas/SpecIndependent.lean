import Init

namespace DecimalComparisonSpec

def coefficientLimit : Nat := 2 ^ 256
def minExponent : Int := -(Int.ofNat (2 ^ 63))
def maxExponent : Int := Int.ofNat (2 ^ 63 - 1)

structure Stored where
  coefficient : Nat
  coefficientInRange : coefficient < coefficientLimit
  exponent : Int
  exponentAtLeastMin : minExponent ≤ exponent
  exponentAtMostMax : exponent ≤ maxExponent
  sign : Bool

inductive Operator where
  | lt
  | le
  | gt
  | ge
  | eq
  | ne

def referenceResult (op : Operator) (x y : Stored) : Bool :=
  let commonExponent := min x.exponent y.exponent
  let scaled (number : Stored) : Int :=
    let shift := min 78 (Int.toNat (number.exponent - commonExponent))
    let magnitude := Int.ofNat (number.coefficient * 10 ^ shift)
    if number.sign then -magnitude else magnitude
  let left := scaled x
  let right := scaled y
  match op with
  | .lt => decide (left < right)
  | .le => decide (left ≤ right)
  | .gt => decide (left > right)
  | .ge => decide (left ≥ right)
  | .eq => decide (left = right)
  | .ne => decide (left ≠ right)

def Target (execute : Operator → Stored → Stored → Option Bool) : Prop :=
  ∀ (op : Operator) (x y : Stored),
    execute op x y = some (referenceResult op x y)

end DecimalComparisonSpec
