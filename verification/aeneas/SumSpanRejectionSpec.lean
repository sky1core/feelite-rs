import SumGroupsSpec

namespace Feelite.SumSpanRejectionSpec

open Aeneas Aeneas.Std
open SumGroupsSpec (Group coeff Ordered PairInputs Apart Outputs Produced kept subtotalSum
  Converted Arranged Partition)
open SumBandFoldSpec (total)
open SignedSumAccumulatorSpec (value signed)
open DivisionSpec (decimalValue FitsStorage)
open feelite_decnum
open fixed_exact.normalized (separated_exact_sum_cannot_fit separated_fixed_sum_cannot_fit)
open wide (Wide)

def Low (c : Int) (m p : Nat) : Prop :=
  2 * c.natAbs < 10 ^ m ∧ ¬ (10 : Int) ^ (p + 1) ∣ c

def Impossible : Prop :=
  ∀ (c h e : Int) (m p k : Nat), Low c m p → h ≠ 0 → m ≤ k → p + 78 ≤ k →
    ¬ FitsStorage (decimalValue c e + decimalValue h (e + (k : Int)))

structure Gap (lo hi : I64) (k : U128) : Prop where
  call : ∃ d, wide.mean.exponent_gap hi lo = .ok d ∧ d.val = hi.val - lo.val ∧ k.val = d.val.natAbs
  exact : lo.val + (k.val : Int) = hi.val
  bound : k.val < 2 ^ 64

def PairCall (zs : Group) (q : ℚ) : Prop :=
  ∀ x y, zs = [x, y] →
    ∃ k hit, Gap x.exponent y.exponent k ∧ separated_fixed_sum_cannot_fit k = .ok hit ∧
      (hit = true ↔ 78 ≤ k.val) ∧ (hit = true → ¬ FitsStorage q)

def Coefficient (a : Wide) : Int := signed a.words.val a.negative

structure Lower (a : Wide) (m p : U128) : Prop where
  read : wide.Wide.coefficient_words a = .ok a.words.slice
  width : 0 < a.words.val.length ∧ a.words.val.length < 2 ^ 64
  digits : m.val = 20 * a.words.val.length + 1
  padding : p.val + 1 = 20 * a.words.val.length
  room : p.val + 78 < 2 ^ 128
  low : Low (Coefficient a) m.val p.val

def Scaled (os : List Wide) : Prop :=
  ∀ a tail, os = a :: tail →
    ∃ h : Int, h ≠ 0 ∧ subtotalSum os = decimalValue h a.exponent.val

def TailScaled (os : List Wide) : Prop :=
  ∀ a tail, os = a :: tail → Scaled tail

def WideCall (os : List Wide) (q : ℚ) : Prop :=
  ∀ a b rest, os = a :: b :: rest →
    ∃ k m p hit, wide.Wide.impl.exponent a = .ok a.exponent ∧
      wide.Wide.impl.exponent b = .ok b.exponent ∧
      Gap a.exponent b.exponent k ∧ Lower a m p ∧
      separated_exact_sum_cannot_fit k m p = .ok hit ∧
      (hit = true ↔ 20 * a.words.val.length + 77 ≤ k.val) ∧
      (hit = true → ¬ FitsStorage q)

def GapStatement : Prop := ∀ lo hi : I64, lo.val ≤ hi.val → ∃ k, Gap lo hi k

def LowerStatement : Prop :=
  ∀ a : Wide, a.words.val ≠ [] → value a ≠ 0 → ∃ m p, Lower a m p

def DecisionStatement : Prop :=
  (∀ k, separated_fixed_sum_cannot_fit k = .ok (decide (78 ≤ k.val))) ∧
    ∀ (k m p : U128), p.val + 78 < 2 ^ 128 →
      ∃ hit, separated_exact_sum_cannot_fit k m p = .ok hit ∧
        (hit = true ↔ m.val ≤ k.val ∧ p.val + 78 ≤ k.val)

def PairStatement : Prop :=
  Impossible → GapStatement → DecisionStatement →
    ∀ zs, Ordered zs → PairInputs zs → PairCall zs (total zs)

def SmallStatement : Prop :=
  ∀ (g : Group) (e : Int), g.length ≤ 2 ^ 20 →
    (∀ x ∈ g, x.exponent.val + 98 ≤ e) → |total g| < (10 : ℚ) ^ e

def LeadStatement : Prop :=
  SmallStatement →
    ∀ (g : Group) a tail, Produced g a → a.words.val ≠ [] → g.length ≤ 2 ^ 20 →
      (∀ b ∈ tail, ∀ x ∈ g, x.exponent.val + 98 ≤ b.exponent.val) →
      Scaled tail → Scaled (a :: tail)

def DominanceStatement : Prop :=
  SmallStatement → LeadStatement →
    ∀ gs os, Outputs gs os → gs.Pairwise Apart → gs.flatten.length ≤ 2 ^ 20 →
      Scaled (kept os) ∧ TailScaled (kept os)

def WideStatement : Prop :=
  Impossible → GapStatement → DecisionStatement → LowerStatement →
    ∀ os, SumGroupsSpec.Separated os →
      (∀ a ∈ os, a.words.val ≠ [] ∧ value a ≠ 0) →
      TailScaled os → WideCall os (subtotalSum os)

def Ready (xs ys zs : Group) (gs : List Group) (os : List Wide) : Prop :=
  Converted xs ys ∧ Arranged ys zs ∧ Partition zs gs ∧ Outputs gs os

def Statement : Prop :=
  SumGroupsSpec.Contracts → ∀ xs, xs.length ≤ 2 ^ 20 →
    (∃ ys zs gs os, Ready xs ys zs gs os) ∧
    ∀ ys zs, Converted xs ys → Arranged ys zs →
      PairCall zs (total xs) ∧
      ∀ gs os, Partition zs gs → Outputs gs os →
        (total xs = 0 ↔ kept os = []) ∧ Scaled (kept os) ∧ TailScaled (kept os) ∧
        WideCall (kept os) (total xs)

end Feelite.SumSpanRejectionSpec
