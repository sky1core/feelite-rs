import PowerMultiplyProbe
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Feelite.PowerPrefixMultiplySpec

open Aeneas.Std (Result Slice U8 U64 Usize)
open feelite_decnum.rounded_power (multiply_prefix)

abbrev Digits := Slice U8
abbrev Kernel := Digits → Digits → Digits → Result ((Usize × Bool) × Digits)

def digit (xs : Digits) (i : Nat) : Nat :=
  if h : i < xs.val.length then xs.val[i].val else 0

def value (xs : Digits) : Nat :=
  ∑ i ∈ Finset.range xs.val.length, digit xs i * 10 ^ i

def Positive (xs : Digits) : Prop :=
  0 < xs.val.length ∧ (∀ i, digit xs i < 10) ∧ 0 < digit xs (xs.val.length - 1)

structure Inputs (a b ring : Digits) : Prop where
  left : Positive a
  right : Positive b
  space : 0 < ring.val.length
  position : a.val.length + b.val.length ≤ Usize.max
  diagonal : 90 * min a.val.length b.val.length ≤ U64.max

def readPrefix (out : Digits) (n : Nat) : Nat :=
  let cut := n - out.val.length
  ∑ i ∈ Finset.range (n - cut), digit out ((cut + i) % out.val.length) * 10 ^ i

structure Correct (product capacity n : Nat) (lost : Bool) (out : Digits) : Prop where
  size : out.val.length = capacity
  count : 0 < n ∧ 10 ^ (n - 1) ≤ product ∧ product < 10 ^ n
  digits : ∀ i, n - capacity ≤ i → i < n →
    digit out (i % capacity) = product / 10 ^ i % 10
  retained : readPrefix out n = product / 10 ^ (n - capacity)
  discarded : lost = true ↔ product % 10 ^ (n - capacity) ≠ 0

def Target (kernel : Kernel) : Prop :=
  ∀ a b ring, Inputs a b ring →
    ∃ n lost out, kernel a b ring = .ok ((n, lost), out) ∧
      Correct (value a * value b) ring.val.length n.val lost out

def Statement : Prop := Target multiply_prefix

end Feelite.PowerPrefixMultiplySpec
