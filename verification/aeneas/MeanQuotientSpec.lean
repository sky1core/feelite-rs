import ScaledRadicandSpec

namespace Feelite.MeanQuotientSpec

open Aeneas Aeneas.Std
open DivisionCorePremises (wordsValue DivWordFn)
open DivisionSpec (FitsI64 FitsStorage decimalValue)
open RestoringSquareRootSpec (Words)
open ScaledRadicandSpec (Buffer Division)
open AggregateDecimalDownshiftSpec (Nearest signed)
open AggregateDecimalExpansionSpec (blocks numerator Expansion Decision Applied ResultAt First Terminates TooLarge)
open feelite_decnum

abbrev Contracts := AggregateDecimalDownshiftSpec.Contracts ∧ SquareRootResultStorageSpec.ContractsFor SquareRootResultStorageSpec.extracted ∧
  AggregateDigitStreamSpec.Premise

def Satisfiable : Prop :=
  ∃ (store : SquareRootResultStorageSpec.Dependencies) (divide : DivWordFn) (mul : AggregateDigitStreamSpec.MulAddFn),
    SquareRootResultStorageSpec.ContractsFor store ∧
    AggregateDecimalDownshiftSpec.ContractsFor store.rPosition store.mapOr divide ∧ AggregateDigitStreamSpec.MulAdd mul

def extra (d : U64) (e t : Int) : Nat :=
  let appends := if d.val = 1 then 0 else min (e - t).toNat 117
  blocks appends + if d.val ≠ 1 ∨ e < t then 1 else 0

def Best (n d : Nat) (e t : Int) (y : Nat) : Prop :=
  Nearest (n * 10 ^ (e - t).toNat) (d * 10 ^ (t - e).toNat) y

def ticks (m : Nat) (f t : Int) : Nat := m * 10 ^ (f - t).toNat

def Represented (m : Nat) (f t : Int) : Prop :=
  ∀ negative : Bool, decimalValue (signed m negative) f =
    decimalValue (signed (ticks m f t) negative) t

def ValueStatement : Prop :=
  (∀ m : Nat, ∀ f t : Int, t ≤ f → Represented m f t) ∧
  (∀ n d y : Nat, 0 < d → n = y * d → Nearest n d y)

def EmptyStatement : Prop :=
  ∀ (s : Words) (d : U64) (e t : Int), s.val = [] → 0 < d.val →
    Best (wordsValue s.val) d.val e t 0 ∧ decimalValue 0 0 = 0 ∧
    ∀ negative : Bool, decimalValue (signed 0 negative) t = decimalValue 0 0

structure Start (s : Words) (d : U64) (w : Buffer) (r : U64) : Prop where
  run : ∃ q used, Division s d q r ∧ payload.integer_words q = .ok used ∧
    DivisionProof.Trimmed q.val used.val ∧ w.val = q.val.take used.val
  width : w.val.length ≤ s.val.length
  value : wordsValue s.val = numerator w r d
  bound : r.val < d.val

def StartStatement : Prop :=
  AggregateDecimalDownshiftSpec.Contracts → SquareRootResultStorageSpec.ContractsFor SquareRootResultStorageSpec.extracted →
    ∀ (s : Words) (d : U64), 0 < d.val → ∃ w r, Start s d w r

def SpaceStatement : Prop :=
  ∀ (s : Words) (d : U64) (w : Buffer) (r : U64) (e : I64) (t : I32),
    Start s d w r → s.val.length + extra d e.val t.val ≤ Usize.max →
    (e.val < t.val → w.val.length < Usize.max ∧
      ∃ p : U128, 1 ≤ p.val ∧ p.val = (t.val - e.val).toNat) ∧
    (t.val ≤ e.val → r.val ≠ 0 →
      w.val.length + blocks (min (e.val - t.val).toNat 117) < Usize.max)

def Down (w : Buffer) (r : U64) (p : U128) (out : Buffer) : Prop :=
  ∃ dropped q side inc, ∃ v : Buffer, decimal_discard.discard w.slice p = .ok (dropped, q) ∧
    AggregateDecimalDownshiftSpec.Output w.val.length (wordsValue w.val) p.val dropped q ∧
    v.val = q.val.take dropped.used.val ∧ dropped.midpoint (decide (r.val ≠ 0)) = .ok side ∧
    round.half_even_increment (decide (side = .gt)) (decide (side = .eq))
      (decide (wordsValue v.val % 2 = 1)) = .ok inc ∧ Applied v inc out

def DownStatement : Prop :=
  AggregateDecimalDownshiftSpec.Contracts → ∀ (w : Buffer) (r d : U64) (p : U128),
    r.val < d.val → 1 ≤ p.val → w.val.length < Usize.max →
    ∃ out, Down w r p out ∧ out.val.length ≤ w.val.length + 1 ∧
      Nearest (numerator w r d) (d.val * 10 ^ p.val) (wordsValue out.val)

def Up (w : Buffer) (r d : U64) (e t : Int) (out : Buffer) (f : Int) : Prop :=
  let k := (e - t).toNat
  ∃ j v u, First (numerator w r d) d.val k j ∧ Expansion w r d j v u ∧
    (∀ i : Nat, i < j → ∃ z b, Expansion w r d i z b ∧ b.val ≠ 0) ∧
    ((u.val = 0 ∧ out = v ∧ f = e - (j : Int)) ∨
      (u.val ≠ 0 ∧ j = k ∧ f = t ∧
        ∃ c inc, Decision (wordsValue v.val) u d c inc ∧ Applied v inc out))

def UpStatement : Prop :=
  ValueStatement → ∀ (w : Buffer) (r d : U64) (e t : Int),
    r.val < d.val → t ≤ e → ResultAt w r d e t (e - t).toNat →
    ∃ out f, Up w r d e t out f ∧ t ≤ f ∧ f ≤ e ∧ out.val.length ≤ w.val.length + extra d e t ∧
      Best (numerator w r d) d.val e t (ticks (wordsValue out.val) f t)

def Impossible (n d : Nat) (e t : Int) : Prop :=
  (∃ y, Best n d e t y) ∧
    ∀ y, Best n d e t y → ∀ negative, ¬ FitsStorage (decimalValue (signed y negative) t)

def RefusalStatement : Prop :=
  ∀ (n d : Nat) (e t : Int), 0 < d → t ≤ e → TooLarge n d (e - t).toNat →
    Impossible n d e t

def Path (w : Buffer) (r d : U64) (e t : Int) (out : Buffer) (f : Int) : Prop :=
  if e < t then f = t ∧ ∃ p : U128, p.val = (t - e).toNat ∧ Down w r p out
  else Up w r d e t out f

def Output (s : Words) (d : U64) (e t : Int) (out : Buffer) (f : Int) : Prop :=
  t ≤ f ∧ f ≤ max e t ∧ FitsI64 f ∧ out.val.length ≤ s.val.length + extra d e t ∧
    Represented (wordsValue out.val) f t ∧
    Best (wordsValue s.val) d.val e t (ticks (wordsValue out.val) f t)

def Statement : Prop :=
  Contracts → ∀ (s : Words) (d : U64) (e : I64) (t : I32), 0 < d.val →
    s.val.length + extra d e.val t.val ≤ Usize.max →
    if s.val = [] then Best (wordsValue s.val) d.val e.val t.val 0 ∧ decimalValue 0 0 = 0 ∧
        ∀ negative : Bool, decimalValue (signed 0 negative) t.val = decimalValue 0 0
    else ∃ w r, Start s d w r ∧
      (117 < (e.val - t.val).toNat → ¬ Terminates (wordsValue s.val) d.val →
        Impossible (wordsValue s.val) d.val e.val t.val) ∧
      ((e.val - t.val).toNat ≤ 117 ∨ Terminates (wordsValue s.val) d.val →
        ∃ out f, Path w r d e.val t.val out f ∧ Output s d e.val t.val out f)

def PositiveStartStatement : Prop :=
  AggregateDecimalDownshiftSpec.Contracts → ∀ (s : Words) (d : U64), 0 < d.val → ∃ w r, Start s d w r

def StartStepsStatement : Prop :=
  ∀ {s : Words} {d : U64} {w : Buffer} {r : U64}, Start s d w r →
    ∃ q used, ScaledRadicandSpec.Pair s d q r ∧ div_word.div_word_in_place s d = .ok (r, q) ∧
      payload.integer_words q = .ok used ∧ DivisionProof.Trimmed q.val used.val ∧
      w.val = q.val.take used.val

end Feelite.MeanQuotientSpec
