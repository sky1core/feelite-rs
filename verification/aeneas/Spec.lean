import Init

namespace Feelite.ExactComparisonSpec

structure Stored where
  coefficient : Nat
  exponent : Int
  negative : Bool
  coefficientFits : coefficient < 2 ^ 256
  exponentFits : -(2 ^ 63 : Int) ≤ exponent ∧ exponent < (2 ^ 63 : Int)

inductive Operator
  | lt | le | gt | ge | eq | ne

def signedCoefficient (x : Stored) : Int :=
  if x.negative then -(x.coefficient : Int) else (x.coefficient : Int)

def numeratorAt (quantum : Int) (x : Stored) : Int :=
  signedCoefficient x * (10 : Int) ^ (x.exponent - quantum).toNat

def compareExact (op : Operator) (x y : Stored) : Bool :=
  let q := min x.exponent y.exponent
  let a := numeratorAt q x
  let b := numeratorAt q y
  match op with
  | .lt => decide (a < b)
  | .le => decide (a ≤ b)
  | .gt => decide (a > b)
  | .ge => decide (a ≥ b)
  | .eq => decide (a = b)
  | .ne => decide (a ≠ b)

def CorrectComparison (execute : Operator → Stored → Stored → Option Bool) : Prop :=
  ∀ (op : Operator) (x y : Stored), execute op x y = some (compareExact op x y)

end Feelite.ExactComparisonSpec
