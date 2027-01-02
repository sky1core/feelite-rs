import SquareRootStorageDecisionSpec
import AggregateDecimalExpansionSpec

namespace Feelite.ScaledRadicandSpec

open Aeneas Aeneas.Std
open DivisionCorePremises (DivWordFn wordsValue)
open DivisionProof (Trimmed)
open RestoringSquareRootSpec (Words Inputs Correct)
open SquareRootMidpointSpec (Parts num den Bracket Ready isExact)
open SquareRootStorageDecisionSpec (Scaled Trace Conclusion)
open AggregateDecimalDownshiftSpec (Leading)
open AggregateDecimalExpansionSpec (blocks Expansion)
open feelite_decnum

abbrev Buffer := AggregateDigitStreamSpec.Words
abbrev Contracts := SquareRootStorageDecisionSpec.Contracts ∧ AggregateDecimalDownshiftSpec.Contracts ∧ AggregateDigitStreamSpec.Premise
def Satisfiable : Prop :=
  (∃ (r : RestoringSquareRootSpec.Dependencies) (s : SquareRootResultStorageSpec.Dependencies) (divide : DivWordFn),
     RestoringSquareRootSpec.ContractsFor r ∧ SquareRootResultStorageSpec.ContractsFor s ∧
     AggregateDecimalDownshiftSpec.ContractsFor r.rPosition r.mapOr divide ∧
     r.rPosition = s.rPosition ∧ r.mapOr = s.mapOr) ∧
  AggregateDigitStreamSpec.Satisfiable

structure Cut (s : Words) (k : U128) (w : Words) (a : Nat) (b : U64) (sticky : Bool) : Prop where
  call : if k.val = 0 then w = s ∧ b = 0#u64 ∧ sticky = false else
    ∃ out q, decimal_discard.discard s k = .ok (out, q) ∧
      AggregateDecimalDownshiftSpec.Output s.val.length (wordsValue s.val) k.val out q ∧
      w.val = q.val.take out.used.val ∧ b = out.leading_two ∧ sticky = out.sticky
  length : w.val.length ≤ s.val.length
  value : wordsValue s.val = wordsValue w.val * 10 ^ k.val + a
  bound : a < 10 ^ k.val
  leading : Leading k.val a b.val sticky

def CutStatement : Prop :=
  AggregateDecimalDownshiftSpec.Contracts → ∀ (s : Words) (k : U128), ∃ w a b sticky, Cut s k w a b sticky

structure Pair (w : Words) (d : U64) (q : Words) (r : U64) : Prop where
  length : q.val.length = w.val.length
  value : wordsValue w.val = wordsValue q.val * d.val + r.val
  bound : r.val < d.val

def Covered (w : Words) (d : U64) : Prop :=
  d.val = 10 ∨ (w.val.length = 4 ∧ (d.val = 2 ∨ d.val = 5)) ∨
    (0 < w.val.length ∧ ∃ k : Nat, 1 ≤ k ∧ k ≤ 19 ∧ d.val = 10 ^ k)

structure Division (w : Words) (d : U64) (q : Words) (r : U64) : Prop where
  pair : Pair w d q r
  unique : ∀ q' r', Pair w d q' r' → q' = q ∧ r' = r
  call : Covered w d → div_word.div_word_in_place w d = .ok (r, q)

def DivisionStatement : Prop :=
  AggregateDecimalDownshiftSpec.Contracts →
    ∀ (w : Words) (d : U64), 0 < d.val → ∃ q r, Division w d q r

structure Digits (q : Words) (r d : U64) (h : Nat) (v : Buffer) (t : U64) : Prop where
  run : ∃ (used : Usize) (u : Buffer), payload.integer_words q = .ok used ∧
    Trimmed q.val used.val ∧ u.val = q.val.take used.val ∧ Expansion u r d h v t
  length : v.val.length ≤ q.val.length + blocks h
  value : (wordsValue q.val * d.val + r.val) * 10 ^ h = wordsValue v.val * d.val + t.val
  bound : t.val < d.val

def DigitStatement : Prop :=
  AggregateDecimalDownshiftSpec.Contracts → AggregateDigitStreamSpec.Premise →
    ∀ (q : Words) (r d : U64) (h : Nat), r.val < d.val →
    (h ≠ 0 → q.val.length + blocks h < Usize.max) → ∃ v t, Digits q r d h v t

def ScaleStatement : Prop :=
  ∀ c w u d t a i j k h : Nat, 0 < d → k = j - i → h = i - j →
    c = w * 10 ^ k + a → a < 10 ^ k → w * 10 ^ h = u * d + t →
    Scaled (c * 10 ^ i) (d * 10 ^ j) ((u * d + t) * 10 ^ k + a) (d * 10 ^ k)

def rootLen (n : Nat) : Nat := (n + 1) / 2 + 1

def Layout (input root rem trial : Words) : Prop :=
  let len := rootLen input.val.length
  root.val = List.replicate len 0#u64 ∧ rem.val = List.replicate (len + 1) 0#u64 ∧
    trial.val = List.replicate (len + 1) 0#u64

def LayoutStatement : Prop :=
  ∀ input : Words, input.val.length * 32 ≤ Usize.max →
    let len := rootLen input.val.length
    len * 3 + 2 ≤ Usize.max ∧ (∃ root rem trial, Layout input root rem trial) ∧
    ∀ root rem trial, Layout input root rem trial →
      Inputs input root rem trial ∧ rem.val.length = root.val.length + 1 ∧
      input.val.length + 2 ≤ 2 * root.val.length

def DomainStatement : Prop :=
  ∀ e : I64, SquareRootResultStorageSpec.Domain e.val

structure Prepared (s : Words) (d : U64) (i j : Nat) (k : U128) (h : Nat)
    (input : Words) (t b : U64) (a : Nat) (sticky : Bool) : Prop where
  steps : ∃ w q r v, Cut s k w a b sticky ∧ Division w d q r ∧ Digits q r d h v t ∧ input = v.slice
  length : input.val.length ≤ s.val.length + blocks h
  parts : Parts (core.convert.num.FromU128U64.from d) (core.convert.num.FromU128U64.from t) b k.val a sticky
  scale : Scaled (wordsValue s.val * 10 ^ i) (d.val * 10 ^ j)
    (num (wordsValue input.val) (core.convert.num.FromU128U64.from d) (core.convert.num.FromU128U64.from t) k.val a) (den (core.convert.num.FromU128U64.from d) k.val)

def PreparationStatement : Prop :=
  Contracts → ∀ (s : Words) (d : U64) (i j : Nat) (k : U128) (h : Nat), 0 < d.val →
    k.val = j - i → h = i - j →
    (h ≠ 0 → s.val.length + blocks h < Usize.max) →
    ∃ input t b a sticky, Prepared s d i j k h input t b a sticky

def Statement : Prop :=
  Contracts → ∀ (s : Words) (d : U64) (i j : Nat) (k : U128) (h : Nat) (e : I64),
    0 < d.val → -38 ≤ e.val → e.val ≤ 0 →
    k.val = j - i → h = i - j →
    (h ≠ 0 → s.val.length + blocks h < Usize.max) →
    ∃ input t b a sticky, Prepared s d i j k h input t b a sticky ∧
      (input.val.length * 32 ≤ Usize.max →
        (∃ root rem trial, Layout input root rem trial) ∧
        ∀ root rem trial, Layout input root rem trial →
        ∃ out used inc, fixed_sqrt.restoring_root_into input root rem trial = .ok out ∧
          Correct input root rem trial out ∧ payload.integer_words out.2.1 = .ok used ∧
          let exact := isExact used (core.convert.num.FromU128U64.from t) b sticky
          Ready (num (wordsValue input.val) (core.convert.num.FromU128U64.from d) (core.convert.num.FromU128U64.from t) k.val a) (den (core.convert.num.FromU128U64.from d) k.val) (wordsValue out.1.val) exact ∧
          Trace out.1 out.2.1 exact (core.convert.num.FromU128U64.from d) (core.convert.num.FromU128U64.from t) b sticky inc ∧
          Conclusion (wordsValue s.val * 10 ^ i) (d.val * 10 ^ j) out.1 inc e)

def PositiveDivisionStatement : Prop :=
  ∀ (w : Words) (d : U64), 0 < d.val → ∃ q r, Division w d q r ∧
    div_word.div_word_in_place w d = .ok (r, q)

def PreparedSteps (s : Words) (d : U64) (k : U128) (h : Nat)
    (input : Words) (t b : U64) (a : Nat) (sticky : Bool) : Prop :=
  ∃ w q r v, Cut s k w a b sticky ∧ Pair w d q r ∧
    div_word.div_word_in_place w d = .ok (r, q) ∧ Digits q r d h v t ∧ input = v.slice

def PreparedStepsStatement : Prop :=
  ∀ {s : Words} {d : U64} {i j : Nat} {k : U128} {h : Nat}
    {input : Words} {t b : U64} {a : Nat} {sticky : Bool},
    Prepared s d i j k h input t b a sticky → PreparedSteps s d k h input t b a sticky

def PreparationWithDivisionStatement : Prop :=
  Contracts → ∀ (s : Words) (d : U64) (i j : Nat) (k : U128) (h : Nat), 0 < d.val →
    k.val = j - i → h = i - j →
    (h ≠ 0 → s.val.length + blocks h < Usize.max) →
    ∃ input t b a sticky, Prepared s d i j k h input t b a sticky ∧
      PreparedSteps s d k h input t b a sticky

end Feelite.ScaledRadicandSpec
