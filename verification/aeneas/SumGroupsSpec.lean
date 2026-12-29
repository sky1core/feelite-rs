import SumBandFoldSpec
import DecimalPadding

namespace Feelite.SumGroupsSpec

open Aeneas Aeneas.Std
open SumBandFoldSpec (total Band Plan Edge Scratch Trace Final)
open DivisionSpec (FixedExactDecimal coefficientValue exactValue)
open feelite_decnum
open wide (Wide)

abbrev Decimal := FixedExactDecimal
abbrev Group := List Decimal

def PaddingFor (remove : DecimalPadding.RemoveFn)
    (diff : I64 → I64 → Result U64) (cast : U32 → Result I64) : Prop :=
  DecimalPadding.RemovesZeros coefficientValue remove ∧
    (∀ a b, ∃ c, diff a b = .ok c ∧ c.val = (a.val - b.val).natAbs) ∧
    (∀ n, ∃ v, cast n = .ok v ∧ v.val = (n.val : Int))

abbrev Padding := PaddingFor decimal_factors.Uint256.remove_decimal_padding
  feelite_decnum.core.num.I64.abs_diff feelite_decnum.I64.Insts.CoreConvertFromU32.from

abbrev Contracts := Padding ∧ SumBandFoldSpec.Contracts

def Satisfiable : Prop :=
  (∃ remove diff cast, PaddingFor remove diff cast) ∧ SumBandFoldSpec.Satisfiable

def magnitude (x : Decimal) : Nat := coefficientValue x.coefficient

def coeff (x : Decimal) : Int :=
  if x.negative then -(magnitude x : Int) else magnitude x

def Reduced (x : Decimal) : Prop :=
  magnitude x ≠ 0 ∧ (x.exponent.val < I64.max → magnitude x % 10 ≠ 0)

structure Logical (x y : Decimal) : Prop where
  call : fixed_exact.normalized.FixedExactDecimal.without_padding x = .ok y
  zeroTest : Uint256.is_zero y.coefficient = .ok (decide (magnitude y = 0))
  exact : exactValue y = exactValue x
  sign : y.negative = x.negative
  zero : magnitude x = 0 → y = x
  nonzero : magnitude x ≠ 0 → Reduced y

abbrev Converted := List.Forall₂ Logical

def terms (ys : Group) : Group := ys.filter (fun y => decide (magnitude y ≠ 0))

def Ordered (xs : Group) : Prop := xs.Pairwise (fun x y => x.exponent.val ≤ y.exponent.val)

def Arranged (ys xs : Group) : Prop := xs.Perm (terms ys) ∧ Ordered xs

def PairInputs (xs : Group) : Prop :=
  ∀ x y, xs = [x, y] → x.exponent.val < y.exponent.val →
    (coeff x).natAbs < 2 ^ 256 ∧ ¬(10 : Int) ∣ coeff x ∧ coeff y ≠ 0

def Apart (g h : Group) : Prop :=
  ∀ x ∈ g, ∀ y ∈ h, x.exponent.val + 98 ≤ y.exponent.val

def Partition (xs : Group) (gs : List Group) : Prop :=
  gs.flatten = xs ∧ (∀ g ∈ gs, g ≠ [] ∧ Band g) ∧ gs.Pairwise Apart

def Reach : Nat → Wide → Group → Wide → Prop
  | _, a, [], out => out = a
  | i, a, x :: xs, out =>
    ∃ v p work rhs z, Plan i a x v p ∧ Scratch v p work ∧
      Edge i a x v p work rhs z ∧ Reach (i + 1) z xs out

def Origin (g : Group) (out : Wide) : Prop :=
  out.words.val ≠ [] → ∃ x ∈ g, out.exponent = x.exponent

def Produced (g : Group) (out : Wide) : Prop :=
  Reach 0 SumBandFoldSpec.zero g out ∧ Final g out ∧ Origin g out

def Computed (g : Group) : Prop :=
  Trace 0 SumBandFoldSpec.zero g (Produced g) ∧ ∃ out, Produced g out

abbrev Outputs := List.Forall₂ Produced

def kept (os : List Wide) : List Wide := os.filter (fun a => !a.words.val.isEmpty)

def subtotalSum (os : List Wide) : ℚ := (os.map SignedSumAccumulatorSpec.value).sum

def Separated (os : List Wide) : Prop :=
  os.Pairwise (fun a b => a.exponent.val + 98 ≤ b.exponent.val)

def PaddingStatement : Prop := Padding → ∀ x, ∃ y, Logical x y

def ConvertStatement : Prop :=
  PaddingStatement → Padding → ∀ xs, ∃ ys, Converted xs ys

def OrderStatement : Prop := ∀ ys, ∃ xs, Arranged ys xs

def TermsStatement : Prop :=
  ∀ xs ys zs, Converted xs ys → Arranged ys zs →
    zs.length ≤ xs.length ∧ total zs = total xs ∧ ∀ z ∈ zs, Reduced z

def PairStatement : Prop := ∀ xs, (∀ x ∈ xs, Reduced x) → PairInputs xs

def PartitionStatement : Prop := ∀ xs, Ordered xs → ∃ gs, Partition xs gs

def TraceStatement : Prop :=
  ∀ i a xs (P Q : Wide → Prop), Trace i a xs P →
    (∀ out, Reach i a xs out → P out → Q out) →
    Trace i a xs Q ∧ ∃ out, Q out

def OriginStatement : Prop :=
  ∀ g out, Reach 0 SumBandFoldSpec.zero g out → Origin g out

def RunStatement : Prop :=
  TraceStatement → OriginStatement → SumBandFoldSpec.Contracts →
    ∀ g, g.length ≤ 2 ^ 20 → Band g → Computed g

def OutputStatement : Prop :=
  ∀ gs, (∀ g ∈ gs, Computed g) → ∃ os, Outputs gs os

def SumStatement : Prop :=
  ∀ gs os, Outputs gs os → subtotalSum (kept os) = total gs.flatten ∧
    (kept os = [] ↔ ∀ g ∈ gs, total g = 0) ∧
    ∀ a ∈ kept os, a.words.val ≠ [] ∧ SignedSumAccumulatorSpec.value a ≠ 0

def SeparateStatement : Prop :=
  ∀ gs os, Outputs gs os → gs.Pairwise Apart → Separated (kept os)

def Statement : Prop :=
  Contracts → ∀ xs, xs.length ≤ 2 ^ 20 →
    (∃ ys, Converted xs ys) ∧
    ∀ ys, Converted xs ys →
      (∃ zs, Arranged ys zs) ∧
      ∀ zs, Arranged ys zs →
        zs.length ≤ xs.length ∧ total zs = total xs ∧
        (∀ z ∈ zs, Reduced z) ∧ PairInputs zs ∧
        (∃ gs, Partition zs gs) ∧
        ∀ gs, Partition zs gs →
          (∀ g ∈ gs, Computed g) ∧ (∃ os, Outputs gs os) ∧
          ∀ os, Outputs gs os →
            subtotalSum (kept os) = total xs ∧
            (kept os = [] ↔ ∀ g ∈ gs, total g = 0) ∧
            (∀ a ∈ kept os, a.words.val ≠ [] ∧ SignedSumAccumulatorSpec.value a ≠ 0) ∧
            Separated (kept os)

end Feelite.SumGroupsSpec
