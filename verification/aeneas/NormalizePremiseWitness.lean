import NormalizeProof
import NormalizeScaleLink
import NormalizeWideExternalModel

namespace Feelite.DecimalNormalization
open Aeneas Aeneas.Std Result
open Feelite.DivisionCorePremises
open Feelite.DivisionSpec
open feelite.Feelite.ExactComparisonPremiseModels
open private extractedMapOr from DivisionCorePremises
open private searchSame from NormalizeWideExternalModel
open Feelite.NormalizeExtractedBridge (exactPrimitives)

@[instance_reducible] noncomputable def externalModel : DecimalNormalizeExtract.ExternalFunctions where
  fromU32 := fun w => .ok (widen w)
  toI64 := toSigned
  toU64 := toUnsigned
  iteratorRPosition := @feelite_decnum.core.iter.traits.iterator.Iterator.rposition.default
  carryingMulAdd := feelite.core.num.U64.carrying_mul_add
  trailingZeros := fun w => .ok (trailingModel w)
  mapOr := @feelite_decnum.core.option.Option.map_or
  sliceRPosition := @sliceSearch
  firstMut := @firstMutModel.{0}
  vecAsMutSlice := fun _ v => .ok (alloc.vec.Vec.deref_mut v)
  divideSeparate := divSeparate
  divideInPlace := divInPlace


noncomputable section

local instance : DecimalNormalizeExtract.ExternalFunctions := externalModel

theorem modelTrailing : @TrailingZerosContract externalModel := by
  intro w
  exact ⟨trailingModel w, rfl, trailing_correct w⟩

theorem modelWiden : @U32ToI128Contract externalModel := by
  intro w
  exact ⟨widen w, rfl, by exact I128.ofInt_val_eq _⟩

theorem modelSigned : @I128ToI64Contract externalModel := by
  intro w
  constructor
  · intro h
    refine ⟨I64.ofIntCore w.val h, ?_, by exact I64.ofInt_val_eq _⟩
    change toSigned w = _
    unfold toSigned
    rw [dite_eq_left (show -(2 ^ 63 : Int) ≤ w.val ∧ w.val < 2^63 from h)]
  · intro h
    refine ⟨PUnit.unit, ?_⟩
    change toSigned w = _
    unfold toSigned
    rw [dite_eq_right (show ¬ (-(2 ^ 63 : Int) ≤ w.val ∧ w.val < 2^63) from h)]

theorem modelUnsigned : @I128ToU64Contract externalModel := by
  intro w h1 h2
  refine ⟨U64.ofNatCore w.val.toNat (by change w.val.toNat < 2^64; omega), ?_, ?_⟩
  · change toUnsigned w = _
    unfold toUnsigned
    rw [dite_eq_left ⟨h1,h2⟩]
  · simp [Int.toNat_of_nonneg h1]

theorem modelInPlace : @InPlaceDivContract externalModel :=
  fun w d _ _ hd => divInPlace_correct w d (decimal_pos hd)

theorem modelSeparate : @SeparateDivContract externalModel :=
  fun w out d _ _ hd hlen => divSeparate_correct w out d (decimal_pos hd) hlen

theorem modelSearch : @RPositionContract externalModel := by
  classical
  intro i _ _ rest₀ model
  refine ⟨rest₀, Eq.trans ?_ model⟩
  change (if h : U64 = U64 then Feelite.SliceSearch.model (h ▸
      DecimalNormalizeExtract.payload.integer_words.closure.Insts.CoreOpsFunctionFnMutTupleShared1U64Bool)
      i.slice.val.length i () else .fail .assertionFailure) = DivisionCorePremises.rPositionModel i
  rw [dite_eq_left rfl]
  exact searchSame _ _

theorem modelMapAgreement : @MapOrAgreement externalModel := by
  intro o
  rfl

theorem modelFirst :
    FirstMutPremise.{0} (@DecimalNormalizeExtract.core.slice.Slice.first_mut externalModel) := by
  intro T s
  exact ⟨_, rfl, by split <;> intros <;> rfl⟩

structure ExistingReferencePremises : Prop where
  mapOr : ReferenceMapOrContract
  multiply : IntrinsicPremise feelite.core.num.U64.carrying_mul_add
  first : FirstMutPremise.{0} feelite.core.slice.Slice.first_mut

theorem modelView :
    ∀ words : alloc.vec.Vec U64, ∃ back,
      externalModel.vecAsMutSlice alloc.alloc.Global words = .ok (words.slice, back) := by
  intro words
  exact ⟨_, rfl⟩

structure SimultaneousContracts (ext : DecimalNormalizeExtract.ExternalFunctions) : Prop where
  trailing : @TrailingZerosContract ext
  fromU32 : @U32ToI128Contract ext
  separate : @SeparateDivContract ext
  inPlace : @InPlaceDivContract ext
  search : @RPositionContract ext
  mapAgreement : @MapOrAgreement ext
  map : ReferenceMapOrContract
  toI64 : @I128ToI64Contract ext
  toU64 : @I128ToU64Contract ext
  scale : @ScaleModelContract ext
  view : ∀ words : alloc.vec.Vec U64, ∃ back,
    ext.vecAsMutSlice alloc.alloc.Global words = .ok (words.slice, back)

theorem simultaneous (reference : ExistingReferencePremises) :
    SimultaneousContracts externalModel :=
  ⟨modelTrailing,modelWiden,modelSeparate,modelInPlace,modelSearch,modelMapAgreement,
    reference.mapOr,modelSigned,modelUnsigned,
    model_scale_contract reference.multiply reference.multiply modelFirst reference.first, modelView⟩

theorem normalized
    (trailing : @TrailingZerosContract exactPrimitives)
    (search : SliceSearch.LastIndex (@NormalizeWordSearch.find exactPrimitives))
    (multiply : IntrinsicPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut)
    (view : ∀ words : alloc.vec.Vec U64, ∃ back,
      feelite_decnum.alloc.vec.Vec.as_mut_slice alloc.alloc.Global words = .ok (words.slice, back))
    (words : alloc.vec.Vec U64) (used : Usize) (exp : I128) (negative : Bool)
    (inside : used.val ≤ words.val.length) (trim : NonzeroEnd (words.val.take used.val))
    (range : DistanceFits exp.val) :
    NormalizeWordsObservation words used exp negative :=
  normalize_words_model_full trailing search multiply first view words used exp negative inside trim range

def ReferenceMapFor (m : Option Usize → Result Usize) : Prop :=
  m none = .ok 0#usize ∧
    ∀ i : Usize, i.val < Usize.max → m (some i) = mapOrModel (some i)

theorem model_reference_map : ReferenceMapFor mapOrModel := ⟨rfl, fun _ _ => rfl⟩

theorem unrestricted_reference_map_countermodel :
    ∃ m : Option Usize → Result Usize, m none = .ok 1#usize ∧ ¬ ReferenceMapFor m := by
  refine ⟨fun _ => .ok 1#usize, rfl, ?_⟩
  intro h
  have hr : Result.ok 1#usize = Result.ok 0#usize := h.1
  exact (by decide : (1#usize) ≠ 0#usize) (Result.ok_injective hr)

theorem reference_models_satisfiable :
    ∃ (map : Option Usize → Result Usize) (mul : IntrinsicFn) (first : FirstMutFn.{0}),
      ReferenceMapFor map ∧ IntrinsicPremise mul ∧ FirstMutPremise first := by
  obtain ⟨mul, hm⟩ := intrinsic_satisfiable
  obtain ⟨first, hf⟩ := first_mut_satisfiable
  exact ⟨mapOrModel, mul, first, model_reference_map, hm, hf⟩

#print axioms reference_models_satisfiable
#print axioms simultaneous
#print axioms normalized

end

end Feelite.DecimalNormalization
