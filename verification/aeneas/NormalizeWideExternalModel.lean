import NormalizeTerminal
import NormalizeTrimLink
import NormalizeReference.CoreWorld.PremiseModels
import WordOperationModels

namespace Feelite.DecimalNormalization

open Aeneas Aeneas.Std Result
open Feelite.DivisionCorePremises

def widen (w : U32) : I128 := I128.ofIntCore w.val (by scalar_tac)

def toSigned (x : I128) : Result (core.result.Result I64 core.num.error.TryFromIntError) :=
  if h : -(2 ^ 63 : Int) ≤ x.val ∧ x.val < 2^63 then .ok (.Ok (I64.ofIntCore x.val h))
  else .ok (.Err PUnit.unit)

def toUnsigned (x : I128) : Result (core.result.Result U64 core.num.error.TryFromIntError) :=
  if h : 0 ≤ x.val ∧ x.val < 2 ^ 64 then
    .ok (.Ok (U64.ofNatCore x.val.toNat (by change x.val.toNat < 2^64; omega)))
  else .ok (.Err PUnit.unit)

noncomputable def sliceSearch {T P A B : Type}
    (cb : core.ops.function.FnMut P A Bool)
    (_ : core.iter.traits.exact_size.ExactSizeIterator (core.slice.iter.Iter T) A)
    (_ : core.iter.traits.double_ended.DoubleEndedIterator (core.slice.iter.Iter T) B)
    (it : core.slice.iter.Iter T) (f : P) : Result (Option Usize × core.slice.iter.Iter T) := by
  classical
  exact if h : A = T then Feelite.SliceSearch.model (h ▸ cb) it.slice.val.length it f else .fail .assertionFailure

private theorem searchSame (n : Nat) (i : WordIter) :
    Feelite.SliceSearch.model DecimalNormalizeExtract.payload.integer_words.closure.Insts.CoreOpsFunctionFnMutTupleShared1U64Bool n i () =
      Feelite.SliceSearch.nonzeroFromBack n i :=
  Feelite.SliceSearch.model_nonzero _ (fun _ => rfl) n i

end Feelite.DecimalNormalization

namespace Feelite.DecimalNormalizeModel

open Aeneas Aeneas.Std Result
open Feelite.DivisionCorePremises
open Feelite.DecimalNormalization
open feelite.Feelite.ExactComparisonPremiseModels

set_option linter.concreteInstances false

private noncomputable def intrinsicModel : IntrinsicFn :=
  Classical.choose intrinsic_satisfiable

private theorem intrinsicModel_holds : IntrinsicPremise intrinsicModel :=
  Classical.choose_spec intrinsic_satisfiable

private def countIterator {Self A : Type}
    (next : Self → Result (Option A × Self)) : Nat → Self → Result Nat
  | 0, _ => .fail .integerOverflow
  | n + 1, it => do
    let (x, it') ← next it
    match x with
    | none => .ok 0
    | some _ =>
      let m ← countIterator next n it'
      .ok (m + 1)

private def searchIterator {Self P A : Type}
    (next : Self → Result (Option A × Self)) (cb : core.ops.function.FnMut P A Bool) :
    Nat → Self → P → Result (Option Usize × Self)
  | 0, it, _ => .ok (none, it)
  | n + 1, it, f => do
    let (x, it') ← next it
    match x with
    | none => .ok (none, it')
    | some value =>
      let (found, newState) ← cb.call_mut f value
      if found then
        if h : n < 2 ^ UScalarTy.Usize.numBits then .ok (some (Usize.ofNatCore n h), it')
        else .fail .integerOverflow
      else searchIterator next cb n it' newState

/-- Only the slice specialization is contracted in the normalization proof. The other
iterator field nevertheless has a concrete model using its method dictionaries. -/
private noncomputable def iteratorModel {Self P A B C : Type}
    (it : core.iter.traits.iterator.Iterator Self A)
    (cb : core.ops.function.FnMut P A Bool)
    (_ : core.iter.traits.exact_size.ExactSizeIterator Self B)
    (back : core.iter.traits.double_ended.DoubleEndedIterator Self C)
    (s : Self) (f : P) : Result (Option Usize × Self) := by
  classical
  exact if h : C = A then do
    let n ← countIterator it.next (Usize.max + 1) s
    searchIterator back.next_back (h ▸ cb) n s f
  else .fail .assertionFailure

/-- The same mathematical division and trim operations as the four-word witness, with
explicit first-element and multiply-carry models for the extracted scaling loop. -/
@[instance_reducible] noncomputable def externalModel : DecimalNormalizeExtract.ExternalFunctions where
  fromU32 := fun w => .ok (widen w)
  toI64 := toSigned
  toU64 := toUnsigned
  iteratorRPosition := @iteratorModel
  carryingMulAdd := intrinsicModel
  trailingZeros := fun w => .ok (trailingModel w)
  mapOr := fun cb o defaultValue f =>
    match o with
    | none => .ok defaultValue
    | some x => cb.call_once f x
  sliceRPosition := @sliceSearch
  firstMut := @firstMutModel.{0}
  vecAsMutSlice := fun _ v => .ok (alloc.vec.Vec.deref_mut v)
  divideSeparate := divSeparate
  divideInPlace := divInPlace

theorem trailing : @TrailingZerosContract externalModel := by
  intro w
  exact ⟨trailingModel w, rfl, trailing_correct w⟩

theorem fromU32 : @U32ToI128Contract externalModel := by
  intro w
  exact ⟨widen w, rfl, I128.ofInt_val_eq _⟩

theorem toI64 : @I128ToI64Contract externalModel := by
  intro w
  constructor
  · intro h
    refine ⟨I64.ofIntCore w.val h, ?_, I64.ofInt_val_eq _⟩
    change toSigned w = _
    unfold toSigned
    rw [dite_eq_left (show -(2^63 : Int) ≤ w.val ∧ w.val < 2^63 from h)]
  · intro h
    refine ⟨PUnit.unit, ?_⟩
    change toSigned w = _
    unfold toSigned
    rw [dite_eq_right (show ¬ (-(2^63 : Int) ≤ w.val ∧ w.val < 2^63) from h)]

theorem toU64 : @I128ToU64Contract externalModel := by
  intro w h₁ h₂
  refine ⟨U64.ofNatCore w.val.toNat (by change w.val.toNat < 2^64; omega), ?_, ?_⟩
  · change toUnsigned w = _
    unfold toUnsigned
    rw [dite_eq_left ⟨h₁, h₂⟩]
  · simp [Int.toNat_of_nonneg h₁]

theorem allPositiveInPlace :
    ∀ (s : Slice U64) (d : U64), 0 < d.val →
      ∃ r q, @DecimalNormalizeExtract.div_word.div_word_in_place externalModel s d = .ok (r, q) ∧
        q.val.length = s.val.length ∧
        wordsValue s.val = wordsValue q.val * d.val + r.val ∧ r.val < d.val :=
  divInPlace_correct

theorem inPlace (W : Nat) : @InPlaceDivContractFor externalModel W :=
  fun s d _ _ h => divInPlace_correct s d (decimal_pos h)

theorem separate (W : Nat) : @SeparateDivContractFor externalModel W :=
  fun w out d _ _ hd hlen => divSeparate_correct w out d (decimal_pos hd) hlen

theorem search (W : Nat) : @RPositionContractFor externalModel W := by
  classical
  intro i _ _ _ rest₀ model
  refine ⟨rest₀, Eq.trans ?_ model⟩
  change (if h : U64 = U64 then Feelite.SliceSearch.model
      (h ▸ DecimalNormalizeExtract.payload.integer_words.closure.Insts.CoreOpsFunctionFnMutTupleShared1U64Bool)
      i.slice.val.length i () else .fail .assertionFailure) = DivisionCorePremises.rPositionModel i
  rw [dite_eq_left rfl]
  exact DecimalNormalization.searchSame _ _

theorem mapOr (W : Nat) : @LocalMapOrContractFor externalModel W := by
  refine ⟨rfl, ?_⟩
  intro i _
  rfl

theorem multiplyModel :
    IntrinsicPremise externalModel.carryingMulAdd :=
  intrinsicModel_holds

theorem firstElementModel :
    FirstMutPremise.{0} externalModel.firstMut :=
  fun _ => ⟨_, rfl, by split <;> intros <;> rfl⟩

#print axioms trailing
#print axioms fromU32
#print axioms toI64
#print axioms toU64
#print axioms allPositiveInPlace
#print axioms inPlace
#print axioms separate
#print axioms search
#print axioms mapOr
#print axioms multiplyModel
#print axioms firstElementModel

end Feelite.DecimalNormalizeModel
