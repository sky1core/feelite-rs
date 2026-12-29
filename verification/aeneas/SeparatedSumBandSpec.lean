import ExactDecimalArithmeticSpec

namespace Feelite.SeparatedSumBandSpec

open Aeneas.Std (U128 Result)
open ExactDecimalArithmeticSpec (decimalValue FitsStorage)
open feelite_decnum.fixed_exact.normalized
  (separated_exact_sum_cannot_fit separated_fixed_sum_cannot_fit)

abbrev PairGuard := U128 → Result Bool
abbrev WideGuard := U128 → U128 → U128 → Result Bool

def Total (low high e : Int) (gap : Nat) : ℚ :=
  decimalValue low e + decimalValue high (e + (gap : Int))

def Pair (guard : PairGuard) : Prop :=
  ∀ gap : U128, gap.val < 2 ^ 64 →
    ∃ hit, guard gap = .ok hit ∧ (hit = true ↔ 78 ≤ gap.val) ∧
      (hit = true → ∀ low high e : Int, low.natAbs < 2 ^ 256 →
        ¬ (10 : Int) ∣ low → high ≠ 0 →
        ¬ FitsStorage (Total low high e gap.val))

def contribution (terms : List (Int × Nat)) : Int :=
  (terms.map (fun t => t.1 * 10 ^ t.2)).sum

def Earlier (terms : List (Int × Nat)) (k : Nat) : Prop :=
  terms.length < 2 ^ 64 ∧ ∀ t ∈ terms, t.1.natAbs < 2 ^ 256 ∧ t.2 + 98 ≤ k

def Dominance : Prop :=
  ∀ (terms : List (Int × Nat)) (k : Nat) (last : Int),
    Earlier terms k → last ≠ 0 → contribution terms + last * 10 ^ k ≠ 0

def Bands (guard : WideGuard) : Prop :=
  ∀ (gap bound padding : U128) (w : Nat),
    gap.val < 2 ^ 64 → 0 < w → w < 2 ^ 64 →
    bound.val = 20 * w + 1 → padding.val + 1 = 20 * w →
    ∃ hit, guard gap bound padding = .ok hit ∧ (hit = true ↔ 20 * w + 77 ≤ gap.val) ∧
      (hit = true → ∀ (low e : Int) (terms : List (Int × Nat)) (k : Nat) (last : Int),
        low ≠ 0 → low.natAbs < 2 ^ (64 * w) → Earlier terms k → last ≠ 0 →
        ¬ FitsStorage (Total low (contribution terms + last * 10 ^ k) e gap.val))

def PairStatement : Prop := Pair separated_fixed_sum_cannot_fit
def BandStatement : Prop := Bands separated_exact_sum_cannot_fit

end Feelite.SeparatedSumBandSpec
