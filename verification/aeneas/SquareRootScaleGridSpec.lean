import DivisionWordProofs

namespace Feelite.SquareRootScaleGridSpec

open Aeneas Aeneas.Std
open DivisionCorePremises (WordIter mapOrModel rPositionModel wordsValue radix)
open DivisionSpec (FixedExactDecimal)
open private extractedRPosition extractedMapOr from DivisionCorePremises
open feelite_decnum

abbrev Search := WordIter → Result (Option Usize × WordIter)
abbrev Index := Option Usize → Result Usize

structure ContractsFor (search : Search) (index : Index) : Prop where
  searchLast : ∀ it, it.i = 0 →
    ∀ i rest₀, rPositionModel it = .ok (i, rest₀) → ∃ rest, search it = .ok (i, rest)
  usedLength : index none = .ok 0#usize ∧
    ∀ i, i.val < Usize.max → index (some i) = mapOrModel (some i)

abbrev Contracts := ContractsFor extractedRPosition extractedMapOr
def Satisfiable : Prop := ∃ search index, ContractsFor search index

def ZeroValue : Prop :=
  ∃ out : FixedExactDecimal, fixed_exact.normalized.FixedExactDecimal.from_u64 0#u64 = .ok out ∧
    out.coefficient.val = List.replicate 4 0#u64 ∧ out.exponent = 0#i64 ∧ out.negative = false

def CountStatement : Prop :=
  Contracts → ∀ s : Slice U64,
    ∃ u, payload.integer_words s = .ok u ∧ (u.val = 0 ↔ wordsValue s.val = 0)

def Within (num den q : Nat) : Prop :=
  den * (q - 2) ^ 2 ≤ num ∧ num ≤ den * (q + 2) ^ 2

def TinyStatement : Prop :=
  ∀ w n d k : Nat, n < radix ^ w → 0 < d → 20 * w + 2 < k → 4 * n < d * 10 ^ k

end Feelite.SquareRootScaleGridSpec
