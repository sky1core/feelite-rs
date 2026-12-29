import BoundIncrementSpec
import RoundedPowerBracket

/-!
Control flow of `rounded_power::Bound::multiply_assign`, written by hand over the extracted
`multiply_prefix` and `Bound::increment`, and the endpoint product that it is required to leave.
No theorem relates `multiplyAssign`, `prefixOf` or `retain` to the Rust functions.
`prefixOf` is `Bound::prefix`, `rhs.unwrap_or(self)` is `Option.getD`, and the `for` loop over
`0..self.len` is a recursion over the number of remaining iterations.
-/

namespace Feelite.RoundedPowerMultiplySpec

open Aeneas Aeneas.Std Result
open feelite_decnum.rounded_power (Bound multiply_prefix)
open Feelite.RoundedPowerBracket (Endpoint multiply)

/-- `self.prefix()`. -/
def prefixOf (b : Bound) : Result (Slice U8) :=
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) b.digits
    { «end» := b.len }

/-- `for i in 0..len { digits[i] = ring[(i + dropped) % precision] }`. -/
def retain (ring : Slice U8) (dropped precision : Usize) : Nat → Usize → Slice U8 →
    Result (Slice U8)
  | 0, _, digits => ok digits
  | count + 1, i, digits => do
    let j ← i + dropped
    let k ← j % precision
    let digit ← Slice.index_usize ring k
    let digits1 ← Slice.update digits i digit
    let i1 ← i + 1#usize
    retain ring dropped precision count i1 digits1

def multiplyAssign (self : Bound) (rhs : Option Bound) (up : Bool) (ring : Slice U8) :
    Result (Bound × Slice U8) := do
  let other := rhs.getD self
  let exp ← self.exp + other.exp
  let left ← prefixOf self
  let right ← prefixOf other
  let ((position, lost), ring1) ← multiply_prefix left right ring
  let precision := Slice.len ring1
  let dropped := core.num.Usize.saturating_sub position precision
  let exp1 ← exp + UScalar.hcast .I128 dropped
  let len ← position - dropped
  let digits ← retain ring1 dropped precision len.val 0#usize self.digits
  let cut : Bound := { digits := digits, len := len, exp := exp1 }
  if up && lost then do
    let (carried, _) ← Bound.increment cut
    ok (carried, ring1)
  else ok (cut, ring1)

/-- The active digits of a bound are a positive decimal coefficient, and the bound has the
coefficient and exponent of the endpoint. -/
structure Denotes (b : Bound) (e : Endpoint) : Prop where
  range : 0 < b.len.val ∧ b.len.val ≤ b.digits.val.length
  positive : PowerPrefixMultiplySpec.Positive (BoundIncrementSpec.active b.digits b.len.val)
  coefficient : BoundIncrementSpec.coefficient b = e.coefficient
  exponent : b.exp.val = e.exponent

structure Inputs (self : Bound) (rhs : Option Bound) (ring : Slice U8) (a b : Endpoint) :
    Prop where
  left : Denotes self a
  right : Denotes (rhs.getD self) b
  precision : 0 < ring.val.length ∧ ring.val.length ≤ self.digits.val.length
  position : self.len.val + (rhs.getD self).len.val ≤ Usize.max
  diagonal : 90 * min self.len.val (rhs.getD self).len.val ≤ U64.max
  exponent : I128.min ≤ a.exponent + b.exponent ∧
    a.exponent + b.exponent + (self.len.val + (rhs.getD self).len.val) < I128.max

/-- The bound left in `self` denotes the endpoint product at the precision of the ring, keeps
its storage length, and holds at most as many digits as the ring. -/
def Target (kernel : Bound → Option Bound → Bool → Slice U8 → Result (Bound × Slice U8)) :
    Prop :=
  ∀ self rhs up ring a b, Inputs self rhs ring a b →
    ∃ out ring1, kernel self rhs up ring = .ok (out, ring1) ∧
      Denotes out (multiply ring.val.length up a b) ∧
      out.len.val ≤ ring.val.length ∧
      out.digits.val.length = self.digits.val.length ∧
      ring1.val.length = ring.val.length

def Statement : Prop := Target multiplyAssign

end Feelite.RoundedPowerMultiplySpec
