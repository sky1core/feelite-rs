import DivisionCarry

namespace Feelite.SumDecimalAlignmentSpec

open Aeneas Aeneas.Std
open DivisionCorePremises (wordsValue radix WordIter rPositionModel mapOrModel)
open DivisionSpec (decimalValue)
open private extractedRPosition extractedMapOr from DivisionCorePremises
open feelite_decnum

abbrev Words := Slice U64
abbrev Scale := Words → Usize → U64 → Result ((Usize × U64) × Words)
abbrev Into := Words → U64 → Words → Result (Usize × Words)

def count (d : Nat) : Nat := (d + 18) / 19

def Full (xs : List U64) (u : Nat) : Prop :=
  0 < u ∧ u ≤ xs.length ∧ radix ^ (u - 1) ≤ wordsValue (xs.take u)

def Clean (xs : List U64) (u n : Nat) : Prop :=
  u ≤ xs.length ∧ wordsValue (xs.take u) = n ∧ (u = 0 ↔ n = 0) ∧
    ∀ w, (xs.take u).getLast? = some w → w.val ≠ 0

def Scaling (f : Scale) : Prop :=
  ∀ (words : Words) (u : Usize) (d : U64), Full words.val u.val →
    u.val + count d.val ≤ words.val.length →
    ∃ v out, f words u d = .ok ((v, 0#u64), out) ∧ out.val.length = words.val.length ∧
      Full out.val v.val ∧
      wordsValue (out.val.take v.val) = wordsValue (words.val.take u.val) * 10 ^ d.val

def Target (f : Into) : Prop :=
  ∀ (input : Words) (d : U64) (output : Words),
    input.val.length + count d.val ≤ output.val.length →
    ∃ v out, f input d output = .ok (v, out) ∧ out.val.length = output.val.length ∧
      Clean out.val v.val (wordsValue input.val * 10 ^ d.val)

def Steps : Prop :=
  ∀ d : U128, ∃ k, wide.mean.decimal_alignment_steps d = .ok k ∧
    k.val = count d.val ∧ ∀ n : Nat, k.val ≤ n ↔ d.val ≤ n * 19

def Shift : Prop :=
  ∀ a b : wide.WideRead, (a.words.val = [] ∨ a.exponent.val ≤ b.exponent.val) →
    ∃ r, wide.mean.right_alignment a b = .ok r ∧
      r.exponent = (if a.words.val = [] then b.exponent else a.exponent) ∧
      r.exponent.val + (r.right_shift.val : Int) = b.exponent.val

def Exact : Prop :=
  ∀ (x base e : Int) (d : Nat), base + (d : Int) = e →
    decimalValue (x * 10 ^ d) base = decimalValue x e

structure Dependencies where
  rPosition : WordIter → Result (Option Usize × WordIter)
  mapOr : Option Usize → Result Usize
  mul : U64 → U64 → U64 → U64 → Result (U64 × U64)
  first : Words → Result (Option U64 × (Option U64 → Words))

structure ContractsFor (d : Dependencies) : Prop where
  rPosition : ∀ it, it.i = 0 →
    ∀ i rest₀, rPositionModel it = .ok (i, rest₀) → ∃ rest, d.rPosition it = .ok (i, rest)
  mapOr : d.mapOr none = .ok 0#usize ∧
    ∀ i, i.val < Usize.max → d.mapOr (some i) = mapOrModel (some i)
  mul : ∀ a b c, ∃ low high, d.mul a b c 0#u64 = .ok (low, high) ∧
    low.val + high.val * radix = a.val * b.val + c.val
  first : ∀ (s : Words) (x : U64) (xs : List U64), s.val = x :: xs →
    ∃ put, d.first s = .ok (some x, put) ∧ ∀ y : U64, (put (some y)).val = y :: xs

noncomputable def extracted : Dependencies where
  rPosition := extractedRPosition
  mapOr := extractedMapOr
  mul := feelite_decnum.core.num.U64.carrying_mul_add
  first := feelite_decnum.core.slice.Slice.first_mut

def Satisfiable : Prop := ∃ d, ContractsFor d
def ScaleStatement : Prop := ContractsFor extracted → Scaling decimal_limb.scale_words
def Statement : Prop := ContractsFor extracted → Target wide.mean.limb_workspace.scale_into

end Feelite.SumDecimalAlignmentSpec
