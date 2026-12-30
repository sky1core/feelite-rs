import TranscendentalIntervalKernelFinal
import SignedSumAccumulatorPremises

namespace Feelite.TranscendentalIntervalKernelModel

open Aeneas Aeneas.Std
open DivisionCorePremises (CombineFn DivWordFn RevWordIter radix wordsValue wordsValue_lt
  encodeWords encodeWords_length wordsValue_encode)
open TranscendentalIntervalKernelSpec (Combine DivideWord Multiply MulAdd IsGe MulFn)
open TranscendentalIntervalGuard (FirstMutEmpty)
open feelite_decnum
open private extractedRPosition extractedMapOr divWordModel fromU8Model from DivisionCorePremises
open private firstModel from SumDecimalAlignmentPremises

abbrev WordCompare := U64 → U64 → Result Ordering
abbrev IteratorCompare := core.cmp.Ord U64 → RevWordIter → RevWordIter → Result Ordering

private def sharedWordOrder (cmp : WordCompare) : core.cmp.Ord U64 where
  eqInst := Shared0A.Insts.CoreCmpEq core.cmp.OrdU64.eqInst
  partialOrdInst := core.cmp.PartialOrdShared core.cmp.OrdU64.partialOrdInst
  cmp := cmp

private noncomputable def extractedIteratorCompare : IteratorCompare :=
  let rev := core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator
    (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U64)
  core.iter.traits.iterator.Iterator.cmp.default rev
    (core.iter.traits.collect.IntoIterator.Blanket rev)

structure PremisesFor (search : AggregateDecimalDownshiftSpec.Search) (index : AggregateDecimalDownshiftSpec.Index)
    (iterCmp : IteratorCompare) (wordCmp : WordCompare)
    (orderEq : Ordering → Ordering → Result Bool)
    (combineWords : CombineFn) (divideWords : DivWordFn) (multiplyWords : MulFn)
    (mulAddWords : U64 → U64 → U64 → U64 → Result (U64 × U64))
    (orderingIsGe : Ordering → Result Bool)
    (first : Slice U64 → Result (Option U64 × (Option U64 → Slice U64)))
    (absDiff : I64 → I64 → Result U64) (fromU32 : U32 → Result I64)
    (fromU8 : U8 → Result I32) : Prop where
  drop : AggregateDecimalDownshiftSpec.ContractsFor search index divideWords
  align : SumDecimalAlignmentSpec.ContractsFor ⟨search, index, mulAddWords, first⟩
  comparison : SignedSumAccumulatorSpec.ComparisonFor (iterCmp (sharedWordOrder wordCmp)) orderEq
  combine : Combine combineWords
  divideWord : DivideWord divideWords
  absDiff : ∀ x y : I64, ∃ z, absDiff x y = .ok z ∧ z.val = (x.val - y.val).natAbs
  fromU32 : ∀ x : U32, ∃ z, fromU32 x = .ok z ∧ z.val = (x.val : ℤ)
  multiply : Multiply multiplyWords
  mulAdd : MulAdd mulAddWords
  isGe : IsGe orderingIsGe
  firstMut : FirstMutEmpty first
  scaleOf : ∀ x : U8, ∃ y, fromU8 x = .ok y ∧ y.val = (x.val : ℤ)

theorem premises_iff : TranscendentalIntervalKernelFinal.Premises ↔
    PremisesFor extractedRPosition extractedMapOr extractedIteratorCompare
      (Shared0A.Insts.CoreCmpOrd.cmp core.cmp.OrdU64)
      core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq radix_carry.combine_equal_width.byOp
      div_word.div_word_in_place fixed_exact.normalized.mul_active core.num.U64.carrying_mul_add
      core.cmp.Ordering.is_ge core.slice.Slice.first_mut
      core.num.I64.abs_diff I64.Insts.CoreConvertFromU32.from
      I32.Insts.CoreConvertFromU8.from := by
  constructor
  · rintro ⟨drop, align, comparison, combine, divideWord, absDiff, fromU32, multiply, mulAdd, isGe,
      firstMut, scaleOf⟩
    exact ⟨drop, align, comparison, combine, divideWord, absDiff, fromU32, multiply, mulAdd, isGe,
      firstMut, scaleOf⟩
  · rintro ⟨drop, align, comparison, combine, divideWord, absDiff, fromU32, multiply, mulAdd, isGe,
      firstMut, scaleOf⟩
    exact ⟨drop, align, comparison, combine, divideWord, absDiff, fromU32, multiply, mulAdd, isGe,
      firstMut, scaleOf⟩

private def encodeSlice (s : Slice U64) (n : ℕ) : Slice U64 :=
  Slice.from (encodeWords s.val.length n) (by
    rw [encodeWords_length]
    exact s.property)

private theorem encodeSlice_length (s : Slice U64) (n : ℕ) :
    (encodeSlice s n).val.length = s.val.length := by
  rw [encodeSlice, Slice.from_val, encodeWords_length]

private theorem encodeSlice_value (s : Slice U64) (n : ℕ)
    (fits : n < radix ^ s.val.length) : wordsValue (encodeSlice s n).val = n := by
  rw [encodeSlice, Slice.from_val, wordsValue_encode _ _ fits]

private def combineModel : CombineFn := fun a b op =>
  let x := wordsValue a.val
  let y := wordsValue b.val
  let widthBound := radix ^ a.val.length
  match op with
  | .Add =>
    .ok (decide (widthBound ≤ x + y),
      encodeSlice a (x + y - (if widthBound ≤ x + y then widthBound else 0)))
  | .Subtract =>
    .ok (decide (x < y), encodeSlice a (x + (if x < y then widthBound else 0) - y))

private theorem combineModel_satisfies : Combine combineModel := by
  intro a b widths
  let x := wordsValue a.val
  let y := wordsValue b.val
  let bound := radix ^ a.val.length
  have hx : x < bound := wordsValue_lt a.val
  have hy : y < bound := by
    change wordsValue b.val < radix ^ a.val.length
    rw [widths]
    exact wordsValue_lt b.val
  constructor
  · let low := x + y - (if bound ≤ x + y then bound else 0)
    have fits : low < bound := by
      dsimp only [low]
      split <;> omega
    refine ⟨decide (bound ≤ x + y), encodeSlice a low, rfl, encodeSlice_length _ _, ?_⟩
    rw [encodeSlice_value a low fits]
    change low + (if decide (bound ≤ x + y) then bound else 0) = x + y
    have hcarry : (if bound ≤ x + y then bound else 0) ≤ x + y := by
      split <;> omega
    simpa only [low, decide_eq_true_eq] using Nat.sub_add_cancel hcarry
  · let low := x + (if x < y then bound else 0) - y
    have fits : low < bound := by
      dsimp only [low]
      split <;> omega
    refine ⟨decide (x < y), encodeSlice a low, rfl, encodeSlice_length _ _, ?_⟩
    rw [encodeSlice_value a low fits]
    change low + y = x + (if decide (x < y) then bound else 0)
    have hborrow : y ≤ x + (if x < y then bound else 0) := by
      split <;> omega
    simpa only [low, decide_eq_true_eq] using Nat.sub_add_cancel hborrow

private theorem divWordModel_satisfies : DivideWord divWordModel := by
  intro words divisor positive
  rw [divWordModel, dite_eq_left positive]
  refine ⟨_, _, rfl, ?_, ?_, Nat.mod_lt _ positive⟩
  · rw [Slice.from_val, encodeWords_length]
  · rw [Slice.from_val, wordsValue_encode]
    · let n := wordsValue words.val
      change n = n / divisor.val * divisor.val + n % divisor.val
      rw [Nat.mul_comm (_ / divisor.val) divisor.val, Nat.add_comm, Nat.mod_add_div]
    · exact (Nat.div_le_self ..).trans_lt (wordsValue_lt words.val)

private def multiplyModel : MulFn := fun a b out =>
  .ok (encodeSlice out (wordsValue a.val * wordsValue b.val))

private theorem multiplyModel_satisfies : Multiply multiplyModel := by
  intro a b out width _
  refine ⟨_, rfl, encodeSlice_length _ _, encodeSlice_value _ _ ?_⟩
  rw [width, pow_add]
  have positive : 0 < radix ^ b.val.length := pow_pos (by decide +kernel) _
  calc
    _ ≤ wordsValue a.val * radix ^ b.val.length :=
      Nat.mul_le_mul_left _ (wordsValue_lt b.val).le
    _ < _ := Nat.mul_lt_mul_of_pos_right (wordsValue_lt a.val) positive

private theorem absDiffFits (x y : I64) : (x.val - y.val).natAbs < 2 ^ UScalarTy.U64.numBits := by
  have hx := x.hBounds
  have hy := y.hBounds
  change -(2 ^ 63 : ℤ) ≤ x.val ∧ x.val < 2 ^ 63 at hx
  change -(2 ^ 63 : ℤ) ≤ y.val ∧ y.val < 2 ^ 63 at hy
  change (x.val - y.val).natAbs < 2 ^ 64
  omega

private def absDiffModel (x y : I64) : Result U64 :=
  .ok (U64.ofNatCore (x.val - y.val).natAbs (absDiffFits x y))

private theorem fromU32Fits (x : U32) : DivisionSpec.FitsI64 (x.val : ℤ) := by
  have hx := x.hBounds
  change x.val < 2 ^ 32 at hx
  unfold DivisionSpec.FitsI64
  omega

private def fromU32Model (x : U32) : Result I64 :=
  .ok (I64.ofIntCore (x.val : ℤ) (fromU32Fits x))

theorem satisfiable : ∃ search index iterCmp wordCmp orderEq combineWords divideWords
    multiplyWords mulAddWords orderingIsGe first absDiff fromU32 fromU8,
    PremisesFor search index iterCmp wordCmp orderEq combineWords divideWords multiplyWords
      mulAddWords orderingIsGe first absDiff fromU32 fromU8 := by
  obtain ⟨d, iterCmp, orderEq, _, _, _, align, comparison, _⟩ := SignedSumAccumulator.satisfiable
  refine ⟨d.rPosition, d.mapOr, fun _ => iterCmp, core.cmp.OrdU64.cmp, orderEq, combineModel,
    divWordModel, multiplyModel, d.mul, fun o => .ok (decide (o ≠ .lt)),
    firstModel, absDiffModel, fromU32Model, fromU8Model, ?_⟩
  refine ⟨⟨align.rPosition, align.mapOr, ?_⟩, ⟨align.rPosition, align.mapOr, align.mul, ?_⟩,
    comparison, combineModel_satisfies, divWordModel_satisfies,
    (fun x y => ⟨_, rfl, U64.ofNatCore_val_eq _⟩),
    (fun x => ⟨_, rfl, I64.ofInt_val_eq (fromU32Fits x)⟩), multiplyModel_satisfies,
    align.mul, fun _ => rfl, ?_, ?_⟩
  · rintro words divisor _ ⟨k, _, _, hk⟩
    exact divWordModel_satisfies words divisor (by rw [hk]; positivity)
  · intro s x xs hs
    refine ⟨s.set_opt 0#usize, ?_, ?_⟩
    · simp only [firstModel, hs, List.head?_cons]
    · intro y
      rw [Slice.set_opt_val_eq, hs]
      rfl
  · intro s hs
    exact ⟨s.set_opt 0#usize, by simp only [firstModel, hs, List.head?_nil]⟩
  · intro x
    exact ⟨_, rfl, I32.ofInt_val_eq _⟩

#print axioms satisfiable
#print axioms premises_iff

end Feelite.TranscendentalIntervalKernelModel
