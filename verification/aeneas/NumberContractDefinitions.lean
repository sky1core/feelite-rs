import NumberProbe
import IteratorOrder
import SliceSearch

open Aeneas Aeneas.Std

namespace Feelite.NumberMultiply

abbrev Iter := core.slice.iter.IterMut U64
def radix : Nat := 2 ^ 64

/-- The backend leaves this Rust intrinsic opaque.
The fourth argument is zero in the extracted body. -/
def IntrinsicContract : Prop :=
  ∀ (x factor incoming : U64), ∃ low high,
    feelite.core.num.U64.carrying_mul_add x factor incoming 0#u64 = .ok (low, high) ∧
    low.val + high.val * radix = x.val * factor.val + incoming.val

end Feelite.NumberMultiply

namespace Feelite.NumberCmp
universe u v w z

export Feelite.IteratorOrder (Exhausts compareLists)

/-- P1: general contract for the opaque Iterator::cmp default method. -/
def IteratorCmpBoundary : Prop :=
  ∀ {Self : Type u} {Input : Type v} {Item : Type w} {RightIter : Type z}
    (leftInst : core.iter.traits.iterator.Iterator Self Item)
    (rightInst : core.iter.traits.collect.IntoIterator Input Item RightIter)
    (ordInst : core.cmp.Ord Item)
    (left : Self) (right : Input) (rightIter : RightIter) (xs ys : List Item)
    (order : Ordering),
    rightInst.into_iter right = Result.ok rightIter →
    Exhausts leftInst left xs → Exhausts rightInst.iteratorInst rightIter ys →
    compareLists ordInst.cmp xs ys = Result.ok order →
    feelite.core.iter.traits.iterator.Iterator.cmp.default
      leftInst rightInst ordInst left right = Result.ok order

/-- P2: general contract for the opaque reference Ord forwarding method. -/
def ReferenceOrdBoundary : Prop :=
  ∀ {Item : Type u} (ordInst : core.cmp.Ord Item) (x y : Item),
    feelite.Shared0A.Insts.CoreCmpOrd.cmp ordInst x y = ordInst.cmp x y

end Feelite.NumberCmp

namespace Feelite.ExactComparisonPremiseModels

open NumberMultiply (radix)
export Feelite.IteratorOrder (IteratorCmpFn ReferenceOrdFn IteratorCmpPremise ReferenceOrdPremise)

abbrev IntrinsicFn := U64 → U64 → U64 → U64 → Result (U64 × U64)

def IntrinsicPremise (f : IntrinsicFn) : Prop :=
  ∀ (x factor incoming : U64), ∃ low high,
    f x factor incoming 0#u64 = Result.ok (low, high) ∧
    low.val + high.val * radix = x.val * factor.val + incoming.val

universe t

abbrev FirstMutFn :=
  ∀ {T : Type t}, Slice T → Result ((Option T) × (Option T → Slice T))

def firstMutModel : FirstMutFn.{t} :=
  fun s => .ok (s.val.head?, fun change => match change with
    | none => s
    | some x => s.setAtNat 0 x)

def FirstMutPremise (f : FirstMutFn.{t}) : Prop :=
  ∀ {T : Type t} (s : Slice T), ∃ write, f s = .ok (s.val.head?, write) ∧
    match s.val.head? with
    | none => write none = s
    | some _ => ∀ v, write (some v) = s.setAtNat 0 v

abbrev AbsDiffFn := I64 → I64 → Result U64
abbrev WordIter := core.slice.iter.Iter U64
abbrev RPositionFn := WordIter → Result (Option Usize × WordIter)

def AbsDiffPremise (f : AbsDiffFn) : Prop :=
  ∀ a b, ∃ d, f a b = .ok d ∧ d.val = (a.val - b.val).natAbs

def rPositionModel : RPositionFn := fun it =>
  Feelite.SliceSearch.nonzeroFromBack it.slice.val.length it

def RPositionPremise (f : RPositionFn) : Prop :=
  ∀ it, it.i = 0 → it.slice.val.length ≤ 8 →
    ∀ i rest₀, rPositionModel it = .ok (i, rest₀) → ∃ rest, f it = .ok (i, rest)

end Feelite.ExactComparisonPremiseModels

namespace Feelite.NumberScale

open ExactComparisonPremiseModels (FirstMutPremise)

abbrev FirstMutContract : Prop := FirstMutPremise feelite.core.slice.Slice.first_mut.{0}

open ExactComparisonPremiseModels

theorem number_intrinsic_defeq :
    NumberMultiply.IntrinsicContract =
      IntrinsicPremise feelite.core.num.U64.carrying_mul_add := rfl

theorem first_mut_defeq :
    FirstMutContract = FirstMutPremise feelite.core.slice.Slice.first_mut.{0} := rfl

end Feelite.NumberScale

namespace Feelite.NumberMagnitude

open ExactComparisonPremiseModels

structure ContractsFor (fi : IntrinsicFn) (ff : FirstMutFn.{0})
    (fc : IteratorCmpFn) (fo : ReferenceOrdFn)
    (fa : AbsDiffFn) (fr : RPositionFn) : Prop where
  intrinsic : IntrinsicPremise fi
  firstMut : FirstMutPremise ff
  iteratorCmp : IteratorCmpPremise fc
  referenceOrd : ReferenceOrdPremise fo
  absDiff : AbsDiffPremise fa
  rPosition : RPositionPremise fr

noncomputable def extractedRPosition : RPositionFn := fun it =>
  feelite.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition
    feelite.feelite_decnum.payload.integer_words.closure.Insts.CoreOpsFunctionFnMutTupleShared1U64Bool
    (feelite.core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT U64)
    (feelite.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U64)
    it ()

abbrev Contracts := ContractsFor
  feelite.core.num.U64.carrying_mul_add
  feelite.core.slice.Slice.first_mut.{0}
  feelite.core.iter.traits.iterator.Iterator.cmp.default.{0,0,0,0}
  feelite.Shared0A.Insts.CoreCmpOrd.cmp.{0}
  feelite.core.num.I64.abs_diff extractedRPosition

theorem contracts_defeq :
    Contracts = ContractsFor
      feelite.core.num.U64.carrying_mul_add
      feelite.core.slice.Slice.first_mut.{0}
      feelite.core.iter.traits.iterator.Iterator.cmp.default.{0,0,0,0}
      feelite.Shared0A.Insts.CoreCmpOrd.cmp.{0}
      feelite.core.num.I64.abs_diff extractedRPosition := rfl

#print axioms contracts_defeq

theorem number_iterator_cmp_defeq :
    NumberCmp.IteratorCmpBoundary.{0,0,0,0} =
      IteratorCmpPremise feelite.core.iter.traits.iterator.Iterator.cmp.default.{0,0,0,0} := rfl

theorem number_reference_ord_defeq :
    NumberCmp.ReferenceOrdBoundary.{0} =
      ReferenceOrdPremise feelite.Shared0A.Insts.CoreCmpOrd.cmp.{0} := rfl

end Feelite.NumberMagnitude
