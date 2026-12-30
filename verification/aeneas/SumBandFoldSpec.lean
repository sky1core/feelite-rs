import SignedSumAccumulatorSpec

namespace Feelite.SumBandFoldSpec

open Aeneas Aeneas.Std
open SignedSumAccumulatorSpec (Normal signed value canonical Prepared)
open SumDecimalAlignmentSpec (Words count)
open DivisionSpec (FixedExactDecimal exactValue decimalValue)
open feelite_decnum
open wide (Wide WideRead)
open wide.mean (RightAlignment)

abbrev Contracts := SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted ∧ SignedSumAccumulatorSpec.Operations

def Satisfiable : Prop :=
  ∃ d initial move add, SumDecimalAlignmentSpec.ContractsFor d ∧ SignedSumAccumulatorSpec.OperationsFor initial move add

def zero : Wide := ⟨SignedSumAccumulatorSpec.empty, 0#i64, false⟩

def cap (i : Nat) : Nat := 4 + 7 * i

def Band : List FixedExactDecimal → Prop
  | [] | [_] => True
  | x :: y :: xs =>
    (x.exponent.val ≤ y.exponent.val ∧ y.exponent.val ≤ x.exponent.val + 97) ∧ Band (y :: xs)

def Valid (i : Nat) (a : Wide) : Prop :=
  Normal a.words.val ∧ a.words.val.length ≤ cap i ∧
    (a.words.val = [] → a.negative = false ∧ a.exponent = 0#i64)

def Ahead (i : Nat) (a : Wide) (x : FixedExactDecimal) : Prop :=
  a.words.val = [] ∨
    (a.exponent.val ≤ x.exponent.val ∧ x.exponent.val ≤ a.exponent.val + 97 * (i : Int))

structure Borrowed (x : FixedExactDecimal) (v : WideRead) : Prop where
  borrow : wide.borrow_fixed_wide x = .ok v
  coefficient : wide.WideRead.coefficient_words v = .ok v.words
  signedWords : wide.WideRead.signed_words v = .ok ⟨v.words, v.negative⟩
  exponent : v.exponent = x.exponent
  sign : v.negative = x.negative
  trimmed : ∃ u, payload.integer_words x.coefficient.to_slice = .ok u ∧
    DivisionProof.Trimmed x.coefficient.val u.val ∧ v.words.val = x.coefficient.val.take u.val
  normal : Normal v.words.val
  length : v.words.val.length ≤ 4
  exact : decimalValue (signed v.words.val v.negative) v.exponent.val = exactValue x

def needed (v : WideRead) (p : RightAlignment) : Nat := v.words.val.length + count p.right_shift.val

structure Plan (i : Nat) (a : Wide) (x : FixedExactDecimal) (v : WideRead)
    (p : RightAlignment) : Prop where
  view : Borrowed x v
  read : wide.Wide.read a = .ok ⟨a.words.slice, a.exponent, a.negative⟩
  coefficient : wide.Wide.coefficient_words a = .ok a.words.slice
  align : wide.mean.right_alignment ⟨a.words.slice, a.exponent, a.negative⟩ v = .ok p
  base : p.exponent = if a.words.val = [] then v.exponent else a.exponent
  shift : p.exponent.val + (p.right_shift.val : Int) = v.exponent.val
  gap : p.right_shift.val ≤ 97 * i
  width : needed v p ≤ 4 + 6 * i

def Scratch (v : WideRead) (p : RightAlignment) (work : Words) : Prop :=
  p.right_shift.val ≠ 0 → work.val.length = needed v p

structure Edge (i : Nat) (a : Wide) (x : FixedExactDecimal) (v : WideRead)
    (p : RightAlignment) (work rhs : Words) (out : Wide) : Prop where
  prepared : Prepared v.words p.right_shift work rhs
  normal : Normal rhs.val
  size : rhs.val.length ≤ needed v p
  add : wide.mean.add_aligned_to a p.exponent ⟨rhs, v.negative⟩ = .ok out
  canonical : canonical out p.exponent
  exact : value out = value a + exactValue x
  valid : Valid (i + 1) out

def Step (i : Nat) (a : Wide) (x : FixedExactDecimal) (Q : Wide → Prop) : Prop :=
  ∃ v p, Plan i a x v p ∧ (∃ work, Scratch v p work) ∧
    ∀ work, Scratch v p work → ∃ rhs out, Edge i a x v p work rhs out ∧ Q out

def Trace : Nat → Wide → List FixedExactDecimal → (Wide → Prop) → Prop
  | _, a, [], Q => Q a
  | i, a, x :: xs, Q => Step i a x (fun out => Trace (i + 1) out xs Q)

def total (xs : List FixedExactDecimal) : ℚ := (xs.map exactValue).sum

def Final (xs : List FixedExactDecimal) (a : Wide) : Prop :=
  Valid xs.length a ∧ value a = total xs ∧
    (total xs = 0 ↔ a.words.val = []) ∧
    (total xs = 0 → a.negative = false ∧ a.exponent = 0#i64)

def BorrowStatement : Prop :=
  SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted → ∀ x, ∃ v, Borrowed x v

def PlanStatement : Prop :=
  ∀ i a x v, i < 2^20 → Ahead i a x → Borrowed x v →
    ∃ p, Plan i a x v p ∧ ∃ work, Scratch v p work

def SizeStatement : Prop :=
  SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted →
    ∀ v p work rhs, Scratch v p work → Prepared v.words p.right_shift work rhs →
      rhs.val.length ≤ needed v p

def GrowthStatement : Prop :=
  ∀ (a b c : List U64) (x y z : Bool), Normal c →
    signed c z = signed a x + signed b y → c.length ≤ max a.length b.length + 1

def MergeStatement : Prop :=
  SizeStatement → GrowthStatement → Contracts →
    ∀ i a x v p work, i < 2^20 → Valid i a → Ahead i a x → Plan i a x v p →
      Scratch v p work → ∃ rhs out, Edge i a x v p work rhs out

def ProgressStatement : Prop :=
  ∀ i a x v p work rhs out (y : FixedExactDecimal), Ahead i a x → Plan i a x v p →
    Edge i a x v p work rhs out →
    x.exponent.val ≤ y.exponent.val → y.exponent.val ≤ x.exponent.val + 97 →
    Ahead (i + 1) out y

def Next : Prop :=
  ∀ i a x, i < 2^20 → Valid i a → Ahead i a x →
    Step i a x (fun _ => True)

def FoldStatement : Prop :=
  Next → ProgressStatement →
    ∀ i a xs, i + xs.length ≤ 2^20 → Valid i a → Band xs →
      (∀ x ys, xs = x :: ys → Ahead i a x) →
      Trace i a xs (fun out => Valid (i + xs.length) out ∧ value out = value a + total xs)

def FinishStatement : Prop :=
  ∀ xs, Trace 0 zero xs (fun a => Valid xs.length a ∧ value a = value zero + total xs) →
    Trace 0 zero xs (Final xs) ∧ ∃ out, Final xs out

def Statement : Prop :=
  Contracts → ∀ xs, xs.length ≤ 2^20 → Band xs →
    Trace 0 zero xs (Final xs) ∧ ∃ out, Final xs out

end Feelite.SumBandFoldSpec
