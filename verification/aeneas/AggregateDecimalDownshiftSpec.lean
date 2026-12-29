import DivisionWordProofs

namespace Feelite.AggregateDecimalDownshiftSpec

open Aeneas Aeneas.Std
open DivisionCorePremises (WordIter DivWordFn mapOrModel rPositionModel wordsValue)
open DivisionProof (Trimmed)
open private extractedRPosition extractedMapOr from DivisionCorePremises
open feelite_decnum

abbrev Words := Slice U64
abbrev Search := WordIter → Result (Option Usize × WordIter)
abbrev Index := Option Usize → Result Usize

structure ContractsFor (search : Search) (index : Index) (divide : DivWordFn) : Prop where
  searchLast : ∀ it, it.i = 0 →
    ∀ i rest₀, rPositionModel it = .ok (i, rest₀) → ∃ rest, search it = .ok (i, rest)
  usedLength : index none = .ok 0#usize ∧
    ∀ i, i.val < Usize.max → index (some i) = mapOrModel (some i)
  division : ∀ words divisor, 0 < words.val.length →
    (∃ k : Nat, 1 ≤ k ∧ k ≤ 19 ∧ divisor.val = 10 ^ k) →
    ∃ r q, divide words divisor = .ok (r, q) ∧ q.val.length = words.val.length ∧
      wordsValue words.val = wordsValue q.val * divisor.val + r.val ∧ r.val < divisor.val

abbrev Contracts := ContractsFor extractedRPosition extractedMapOr div_word.div_word_in_place
def Satisfiable : Prop := ∃ search index divide, ContractsFor search index divide

def Leading (k u pair : Nat) (sticky : Bool) : Prop :=
  ∃ tail, 100 * u = pair * 10 ^ k + tail ∧ tail < 10 ^ k ∧ sticky = decide (tail ≠ 0)

def Summary (n k q pair : Nat) (sticky : Bool) : Prop :=
  ∃ u, n = q * 10 ^ k + u ∧ u < 10 ^ k ∧ Leading k u pair sticky

def Partial (n k q p : Nat) (sticky : Bool) : Prop :=
  1 ≤ p ∧ ∃ removed tail, removed + p = k ∧ (p = 1 → removed = 0) ∧
    n = q * 10 ^ removed + tail ∧ tail < 10 ^ removed ∧ sticky = decide (tail ≠ 0)

def Valid (len n k : Nat) (s : Words) (p : U128) (u : Usize) (b : Bool) : Prop :=
  s.val.length = len ∧ Trimmed s.val u.val ∧ Partial n k (wordsValue s.val) p.val b

def Output (len n k : Nat) (out : decimal_discard.Discard) (q : Words) : Prop :=
  q.val.length = len ∧ Trimmed q.val out.used.val ∧
    Summary n k (wordsValue q.val) out.leading_two.val out.sticky

def DiscardStatement : Prop :=
  Contracts → ∀ (s : Words) (p : U128), 1 ≤ p.val →
    ∃ out q, decimal_discard.discard s p = .ok (out, q) ∧
      Output s.val.length (wordsValue s.val) p.val out q

def MidpointStatement : Prop :=
  ∀ (out : decimal_discard.Discard) (k u d r : Nat), 1 ≤ k → u < 10 ^ k → r < d →
    Leading k u out.leading_two.val out.sticky →
    out.midpoint (decide (r ≠ 0)) = .ok (compare (2 * (d * u + r)) (d * 10 ^ k))

def up (q rem den : Nat) : Bool :=
  decide (den < 2 * rem ∨ (den = 2 * rem ∧ q % 2 = 1))

def rounded (q : Nat) (inc : Bool) : Nat := if inc then q + 1 else q

def signed (x : Nat) (negative : Bool) : Int := if negative then -(x : Int) else x

def Nearest (num den choice : Nat) : Prop :=
  ∀ (negative : Bool) (z : Int),
    let x := signed num negative
    let y := signed choice negative
    |x - y * (den : Int)| ≤ |x - z * (den : Int)| ∧
    (z ≠ y → |x - y * (den : Int)| = |x - z * (den : Int)| → y % 2 = 0)

def RoundStatement : Prop :=
  ∀ q rem den : Nat, rem < den →
    Nearest (q * den + rem) den (rounded q (up q rem den))

def Statement : Prop :=
  Contracts → ∀ (s : Words) (p : U128) (d r : U64), 1 ≤ p.val → r.val < d.val →
    ∃ out q mid inc, decimal_discard.discard s p = .ok (out, q) ∧
      Output s.val.length (wordsValue s.val) p.val out q ∧
      out.midpoint (decide (r.val ≠ 0)) = .ok mid ∧
      let lower := wordsValue (q.val.take out.used.val)
      round.half_even_increment (decide (mid = .gt)) (decide (mid = .eq))
        (decide (lower % 2 = 1)) = .ok inc ∧
      Nearest (wordsValue s.val * d.val + r.val) (d.val * 10 ^ p.val) (rounded lower inc)

end Feelite.AggregateDecimalDownshiftSpec
