import PowerPrefixMultiplySpec
import Mathlib.Order.Interval.Finset.Nat

namespace Feelite.PowerPrefixMultiply

open PowerPrefixMultiplySpec
open Aeneas.Std (U64 Usize Result)
open feelite_decnum.rounded_power (multiply_prefix_loop0_loop0)

def diagonal (a b : Digits) (k : Nat) : Nat :=
  ∑ i ∈ Finset.Ico (k - (b.val.length - 1)) (min k (a.val.length - 1) + 1),
    digit a i * digit b (k - i)

def partialProduct (a b : Digits) (k : Nat) : Nat :=
  ∑ j ∈ Finset.range k, diagonal a b j * 10 ^ j

structure Packed (capacity k low : Nat) (lost : Bool) (out : Digits) : Prop where
  size : out.val.length = capacity
  bound : low < 10 ^ k
  digits : ∀ i, k - capacity ≤ i → i < k →
    digit out (i % capacity) = low / 10 ^ i % 10
  discarded : lost = true ↔ low % 10 ^ (k - capacity) ≠ 0

def Written (before after : Digits) (i d : Nat) : Prop :=
  after.val.length = before.val.length ∧
  ∀ j, j < before.val.length → digit after j = if j = i then d else digit before j

def dropFlag (p k : Nat) (lost : Bool) (out : Digits) : Bool :=
  if p ≤ k then lost || decide (digit out (k % p) ≠ 0) else lost

def Inner (a b : Digits) : Prop :=
  ∀ (k start stop : Usize) (carry : U64),
    k.val < a.val.length + b.val.length - 1 →
    start.val = k.val - (b.val.length - 1) →
    stop.val = min k.val (a.val.length - 1) →
    carry.val ≤ 9 * min a.val.length b.val.length →
    ∃ sum, multiply_prefix_loop0_loop0
      { start := start, «end» := stop, exhausted := false } a b k carry = Result.ok sum ∧
      sum.val = carry.val + diagonal a b k.val

end Feelite.PowerPrefixMultiply
