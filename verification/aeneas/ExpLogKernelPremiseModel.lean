import ExpLogAccuracySpec
import TranscendentalIntervalKernelModel
import Mathlib.Data.Nat.Log

namespace Feelite.ExpLogKernelPremiseModel

open Aeneas Aeneas.Std
open DivisionCorePremises (CombineFn DivWordFn coefficientValue_lt)
open DivisionSpec (coefficientValue)
open TranscendentalIntervalKernelSpec (Combine DivideWord Multiply MulAdd IsGe MulFn)
open TranscendentalIntervalGuard (FirstMutEmpty)
open LogIntervalKernelSpec (Digits UnsignedAbs)
open TranscendentalIntervalKernelModel (IteratorCompare WordCompare)
open feelite_decnum
open private extractedRPosition extractedMapOr from DivisionCorePremises
open private sharedWordOrder extractedIteratorCompare
  from TranscendentalIntervalKernelModel

structure PremisesFor (search : AggregateDecimalDownshiftSpec.Search) (index : AggregateDecimalDownshiftSpec.Index)
    (iterCmp : IteratorCompare) (wordCmp : WordCompare)
    (orderEq : Ordering → Ordering → Result Bool)
    (combineWords : CombineFn) (divideWords : DivWordFn)
    (removePadding : DecimalPadding.RemoveFn) (multiplyWords : MulFn)
    (mulAddWords : U64 → U64 → U64 → U64 → Result (U64 × U64))
    (orderingIsGe : Ordering → Result Bool)
    (first : Slice U64 → Result (Option U64 × (Option U64 → Slice U64)))
    (absDiff : I64 → I64 → Result U64) (fromU32 : U32 → Result I64)
    (fromU8 : U8 → Result I32) (countDigits : Uint256 → Result I64)
    (unsignedAbsI128 : I128 → Result U128) : Prop where
  align : SumDecimalAlignmentSpec.ContractsFor ⟨search, index, mulAddWords, first⟩
  comparison : SignedSumAccumulatorSpec.ComparisonFor (iterCmp (sharedWordOrder wordCmp)) orderEq
  combine : Combine combineWords
  divideWord : DivideWord divideWords
  padding : DecimalPadding.RemovesZeros coefficientValue removePadding
  absDiff : ∀ x y : I64, ∃ z, absDiff x y = .ok z ∧ z.val = (x.val - y.val).natAbs
  fromU32 : ∀ x : U32, ∃ z, fromU32 x = .ok z ∧ z.val = (x.val : ℤ)
  multiply : Multiply multiplyWords
  mulAdd : MulAdd mulAddWords
  isGe : IsGe orderingIsGe
  firstMut : FirstMutEmpty first
  scaleOf : ∀ x : U8, ∃ y, fromU8 x = .ok y ∧ y.val = (x.val : ℤ)
  digits : Digits countDigits
  unsignedAbs : UnsignedAbs unsignedAbsI128

/-- The premises of the kernel theorems are the parameterized contracts at the extracted
operations. -/
def PremisesIff : Prop := (ExpLogAccuracySpec.ExpPremises ∧ ExpLogAccuracySpec.LogPremises) ↔
    PremisesFor extractedRPosition extractedMapOr extractedIteratorCompare
      (Shared0A.Insts.CoreCmpOrd.cmp core.cmp.OrdU64)
      core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq radix_carry.combine_equal_width.byOp
      div_word.div_word_in_place decimal_factors.Uint256.remove_decimal_padding
      fixed_exact.normalized.mul_active core.num.U64.carrying_mul_add
      core.cmp.Ordering.is_ge core.slice.Slice.first_mut
      core.num.I64.abs_diff I64.Insts.CoreConvertFromU32.from
      I32.Insts.CoreConvertFromU8.from decimal_limb.Uint256.digits core.num.I128.unsigned_abs

/-- Some interpretation of the opaque operations satisfies all contracts. -/
def Satisfiable : Prop := ∃ search index iterCmp wordCmp orderEq combineWords divideWords removePadding
    multiplyWords mulAddWords orderingIsGe first absDiff fromU32 fromU8 countDigits unsignedAbsI128,
    PremisesFor search index iterCmp wordCmp orderEq combineWords divideWords removePadding multiplyWords
      mulAddWords orderingIsGe first absDiff fromU32 fromU8 countDigits unsignedAbsI128

theorem premises_iff : PremisesIff := by
  constructor
  · rintro ⟨exp, log⟩
    exact ⟨exp.align, exp.comparison, exp.combine, exp.divideWord, exp.padding, exp.absDiff,
      exp.fromU32, exp.multiply, exp.mulAdd, exp.isGe, exp.firstMut, exp.scaleOf, log.digits,
      log.unsignedAbs⟩
  · intro p
    have common : ExpLogAccuracySpec.Premises :=
      ⟨p.align, p.comparison, p.combine, p.divideWord, p.padding, p.absDiff, p.fromU32,
        p.multiply, p.mulAdd, p.isGe, p.scaleOf⟩
    exact ⟨⟨common, p.firstMut⟩, ⟨common, p.digits, p.unsignedAbs⟩⟩

private theorem digitsFit (c : Uint256) : DivisionSpec.FitsI64 (Nat.log 10 (coefficientValue c) + 1 : ℕ) := by
  have bound : Nat.log 10 (coefficientValue c) < 78 := by
    by_cases h : coefficientValue c = 0
    · simp [h]
    · apply (Nat.log_lt_iff_lt_pow (by decide : 1 < 10) h).2
      exact (coefficientValue_lt c).trans (by decide +kernel)
  unfold DivisionSpec.FitsI64
  norm_num
  omega

private def digitsModel (c : Uint256) : Result I64 :=
  .ok (I64.ofIntCore (Nat.log 10 (coefficientValue c) + 1 : ℕ) (digitsFit c))

private theorem digitsModel_satisfies : Digits digitsModel := by
  intro c nonzero
  refine ⟨_, rfl, ?_⟩
  rw [I64.ofInt_val_eq (digitsFit c), Int.toNat_natCast]
  refine ⟨by omega, ?_, Nat.lt_pow_succ_log_self (by decide) _⟩
  simpa only [Nat.add_sub_cancel] using Nat.pow_log_le_self 10 nonzero

private theorem unsignedAbsFits (v : I128) : v.val.natAbs < 2 ^ UScalarTy.U128.numBits := by
  have hl : -(2 ^ 127 : ℤ) ≤ v.val := by scalar_tac
  have hu : v.val < (2 ^ 127 : ℤ) := by scalar_tac
  change v.val.natAbs < 2 ^ 128
  omega

private def unsignedAbsModel (v : I128) : Result U128 :=
  .ok (U128.ofNatCore v.val.natAbs (unsignedAbsFits v))

private theorem unsignedAbsModel_satisfies : UnsignedAbs unsignedAbsModel := by
  intro v
  exact ⟨_, rfl, U128.ofNatCore_val_eq _⟩

theorem satisfiable : Satisfiable := by
  unfold Satisfiable
  obtain ⟨search, index, iterCmp, wordCmp, orderEq, combineWords, divideWords, multiplyWords,
    mulAddWords, orderingIsGe, first, absDiff, fromU32, fromU8, model⟩ := TranscendentalIntervalKernelModel.satisfiable
  exact ⟨search, index, iterCmp, wordCmp, orderEq, combineWords, divideWords,
    DecimalPadding.model coefficientValue DivisionCorePremises.encode256, multiplyWords,
    mulAddWords, orderingIsGe, first, absDiff, fromU32, fromU8, digitsModel, unsignedAbsModel,
    ⟨model.align, model.comparison, model.combine, model.divideWord,
      DecimalPadding.model_removesZeros _ _ coefficientValue_lt fun _ => DivisionCorePremises.coefficientValue_encode256,
      model.absDiff,
      model.fromU32, model.multiply,
      model.mulAdd, model.isGe, model.firstMut,
      model.scaleOf, digitsModel_satisfies, unsignedAbsModel_satisfies⟩⟩

#print axioms premises_iff
#print axioms satisfiable

end Feelite.ExpLogKernelPremiseModel
