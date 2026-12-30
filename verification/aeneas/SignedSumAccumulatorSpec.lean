import SumDecimalAlignmentSpec

namespace Feelite.SignedSumAccumulatorSpec

open Aeneas Aeneas.Std
open SumDecimalAlignmentSpec (Words count)
open DivisionCorePremises (wordsValue WordIter RevWordIter)
open DivisionSpec (decimalValue)
open private extractedIterCmp from DivisionCorePremises
open feelite_decnum
open wide (Wide WideRead)
open wide.mean.limb_workspace (SignedWords)

abbrev Coeff := alloc.vec.Vec U64
abbrev Add := Coeff → Bool → SignedWords → Result (Bool × Coeff)

def Normal (xs : List U64) : Prop :=
  ∀ w, xs.getLast? = some w → w.val ≠ 0

def signed (xs : List U64) (neg : Bool) : Int :=
  if neg then -(wordsValue xs : Int) else wordsValue xs

def value (v : Wide) : ℚ :=
  decimalValue (signed v.words.val v.negative) v.exponent.val

def canonical (out : Wide) (e : I64) : Prop :=
  Normal out.words.val ∧
    if out.words.val = [] then out.negative = false ∧ out.exponent = 0#i64
    else out.exponent = e

def lex (a b : List U64) : Ordering :=
  List.compareLex (fun x y => compare x.val y.val) a.reverse b.reverse

def LexStatement : Prop :=
  ∀ a b : List U64, a.length = b.length → lex a b = compare (wordsValue a) (wordsValue b)

def Order : Prop :=
  ∀ a b : SignedWords, Normal a.words.val → Normal b.words.val →
    let sub := a.negative != b.negative
    let ord := if sub then compare (wordsValue a.words.val) (wordsValue b.words.val)
               else compare a.words.val.length b.words.val.length
    wide.mean.limb_workspace.signed_order a b = .ok (ord, sub)

def Addition (add : Add) : Prop :=
  ∀ (a : Coeff) (negative : Bool) (b : SignedWords),
    Normal a.val → Normal b.words.val →
    a.val.length < Usize.max → b.words.val.length < Usize.max →
    ∃ sign out, add a negative b = .ok (sign, out) ∧ Normal out.val ∧
      signed out.val sign = signed a.val negative + signed b.words.val b.negative

def Aligned : Prop :=
  ∀ (a : Wide) (e : I64) (b : SignedWords),
    Normal a.words.val → Normal b.words.val →
    a.words.val.length < Usize.max → b.words.val.length < Usize.max →
    (a.words.val = [] ∨ a.exponent = e) →
    ∃ out, wide.mean.add_aligned_to a e b = .ok out ∧ canonical out e ∧
      signed out.words.val out.negative =
        signed a.words.val a.negative + signed b.words.val b.negative

def Prepared (input : Words) (d : U64) (work rhs : Words) : Prop :=
  if d = 0#u64 then rhs = input
  else ∃ u back, wide.mean.limb_workspace.scale_into input d work = .ok (u, back) ∧
    u.val ≤ back.val.length ∧ rhs.val = back.val.take u.val

def Compose : Prop :=
  ∀ (a : Wide) (b : WideRead),
    Normal a.words.val → Normal b.words.val →
    (a.words.val = [] ∨ a.exponent.val ≤ b.exponent.val) →
    a.words.val.length < Usize.max →
    let base := if a.words.val = [] then b.exponent else a.exponent
    let shift := (b.exponent.val - base.val).toNat
    let width := b.words.val.length + count shift
    width < Usize.max →
    ∃ plan, wide.mean.right_alignment ⟨a.words.slice, a.exponent, a.negative⟩ b = .ok plan ∧
      plan.exponent = base ∧ plan.right_shift.val = shift ∧
      ∀ work : Words, (shift ≠ 0 → work.val.length = width) →
        ∃ rhs out, Prepared b.words plan.right_shift work rhs ∧ Normal rhs.val ∧
          wide.mean.add_aligned_to a plan.exponent ⟨rhs, b.negative⟩ = .ok out ∧
          canonical out base ∧
          value out = value a + decimalValue (signed b.words.val b.negative) b.exponent.val

def empty : Coeff := alloc.vec.Vec.from [] (by simp)

structure ComparisonFor (cmp : RevWordIter → RevWordIter → Result Ordering)
    (eq : Ordering → Ordering → Result Bool) : Prop where
  iterCmp : ∀ a b : WordIter, a.i = 0 → b.i = 0 → a.slice.val.length = b.slice.val.length →
    cmp ⟨a⟩ ⟨b⟩ = .ok (lex a.slice.val b.slice.val)
  equal : ∀ a b, eq a b = .ok (decide (a = b))

structure OperationsFor (initial : Result Coeff)
    (move : Result Coeff → Coeff → Result (Coeff × Coeff)) (sum : Add) : Prop where
  fresh : initial = .ok empty
  take : ∀ a, move (.ok empty) a = .ok (a, empty)
  add : Addition sum

abbrev Comparison := ComparisonFor extractedIterCmp
  feelite_decnum.core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq

noncomputable def freshVector := feelite_decnum.alloc.vec.Vec.Insts.CoreDefaultDefault.default U64

noncomputable def moveVector (d : Result Coeff) (a : Coeff) :=
  feelite_decnum.core.mem.take ⟨d⟩ a

abbrev Operations := OperationsFor freshVector moveVector wide.mean.limb_workspace.add_to

def Satisfiable : Prop :=
  ∃ d cmp eq initial move sum,
    SumDecimalAlignmentSpec.ContractsFor d ∧ ComparisonFor cmp eq ∧ OperationsFor initial move sum

def OrderStatement : Prop := Comparison → Order
def AddStatement : Prop := Operations → Aligned
def Statement : Prop := SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted → Operations → Compose

end Feelite.SignedSumAccumulatorSpec
