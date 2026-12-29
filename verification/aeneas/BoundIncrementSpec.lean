import BoundIncrementProbe
import PowerPrefixMultiplySpec

namespace Feelite.BoundIncrementSpec

open Aeneas.Std (Result Slice U8 I128)
open feelite_decnum.rounded_power (Bound)

/-- The same decimal interpretation used by the frozen prefix-product target. -/
def active (digits : Slice U8) (n : Nat) : Slice U8 :=
  Slice.from (digits.val.take n) (by
    simpa only [List.length_take] using
      Nat.le_trans (Nat.min_le_right n digits.val.length) digits.property)

def coefficient (b : Bound) : Nat :=
  PowerPrefixMultiplySpec.value (active b.digits b.len.val)

structure Inputs (b : Bound) : Prop where
  range : 0 < b.len.val ∧ b.len.val ≤ b.digits.val.length
  positive : PowerPrefixMultiplySpec.Positive (active b.digits b.len.val)
  exponent : coefficient b + 1 = 10 ^ b.len.val → b.exp.val < I128.max

structure Correct (before after : Bound) : Prop where
  length : after.len = before.len
  storage : after.digits.val.length = before.digits.val.length
  tail : after.digits.val.drop before.len.val = before.digits.val.drop before.len.val
  positive : PowerPrefixMultiplySpec.Positive (active after.digits after.len.val)
  value :
    (coefficient before + 1 < 10 ^ before.len.val ∧
      coefficient after = coefficient before + 1 ∧ after.exp = before.exp) ∨
    (coefficient before + 1 = 10 ^ before.len.val ∧
      coefficient after = 10 ^ (before.len.val - 1) ∧
      after.exp.val = before.exp.val + 1)

abbrev Kernel := Bound → Result (Bound × (Bound → Bound))

def Target (kernel : Kernel) : Prop :=
  ∀ before, Inputs before → ∃ after back,
    kernel before = .ok (after, back) ∧ Correct before after ∧
      ∀ future, back future = { before with digits := future.digits }

def Statement : Prop := Target Bound.increment

end Feelite.BoundIncrementSpec
