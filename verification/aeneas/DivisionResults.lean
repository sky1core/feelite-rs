import ExpLogScalarKernels
import NormalizeFromLeaves
import NormalizeWordDivision
import DivisionExtractedWords.DivisionExtractedWordProof

namespace Feelite.DivisionResults

open Aeneas Aeneas.Std
open feelite_decnum feelite_decnum.fixed_exp_log
open TranscendentalIntervalKernelSpec (V cap toNI IsGe)
open DivisionSpec (FixedExactDecimal coefficientValue)
open DivisionCorePremises (WordIter rPositionModel normalizeInputValue wordsValue WidthCanonical)
open private extractedRPosition from DivisionCorePremises
open RadixCombineChecked (CarryWord BorrowWord)
open StoredResultSpec (Stored)
open NormalizeExtractedBridge DecimalNormalization
open feelite.Feelite.ExactComparisonPremiseModels (FirstMutPremise)

theorem interval (a : Interval) (d : U64) (pos : 0 < d.val) (room : V a.hi + 1 < cap) :
    ∃ r, a.divided_by_word d = .ok r ∧ toNI r = TranscendentalIntervalKernelMath.divWord (toNI a) d.val :=
  TranscendentalIntervalBasic.dividedByWord WordDivisionTraversal.divide a d pos room

theorem drop (align : SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted) :
    AggregateDecimalDownshiftSpec.Contracts :=
  ExpLogKernelPremises.discardContracts align WordDivisionTraversal.divide

theorem padding
    (search : ∀ it : WordIter, it.i = 0 →
      ∀ i rest₀, rPositionModel it = .ok (i, rest₀) → ∃ rest, extractedRPosition it = .ok (i, rest))
    (zeros : @TrailingZerosContract exactPrimitives) :
    DivisionCorePremises.PaddingPremise decimal_factors.Uint256.remove_decimal_padding :=
  DivisionExtractedWordProof.paddingDerived le_rfl
    (NormalizeFromLeaves.outerOf search zeros WordDivisionTraversal.divide
      (WordDivisionModel.separate_of_traversal (ext := exactPrimitives) 4 rfl))

theorem expLog (align : SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted)
    (comparison : SignedSumAccumulatorSpec.Comparison) (carry : CarryWord core.num.U64.carrying_add)
    (borrow : BorrowWord core.num.U64.borrowing_sub) (mulCarry : feelite_decnum.MulCarryContract)
    (absDiff : ∀ x y : I64, ∃ z, core.num.I64.abs_diff x y = .ok z ∧
      z.val = (x.val - y.val).natAbs)
    (fromU32 : ∀ x : U32, ∃ z, I64.Insts.CoreConvertFromU32.from x = .ok z ∧ z.val = (x.val : ℤ))
    (isGe : IsGe core.cmp.Ordering.is_ge)
    (zeros : @TrailingZerosContract exactPrimitives)
    (firstMut : TranscendentalIntervalGuard.FirstMutEmpty core.slice.Slice.first_mut)
    (scaleOf : ∀ x : U8, ∃ y, I32.Insts.CoreConvertFromU8.from x = .ok y ∧ y.val = (x.val : ℤ))
    (digits : LogIntervalKernelSpec.Digits decimal_limb.Uint256.digits)
    (unsignedAbs : LogIntervalKernelSpec.UnsignedAbs core.num.I128.unsigned_abs) :
    (∀ (x : FixedExactDecimal) (s : DecimalScale), s.val ≤ 38 →
      ExpLogAccuracySpec.ExpContract x s) ∧
    (∀ (x : FixedExactDecimal) (s : DecimalScale), coefficientValue x.coefficient ≠ 0 →
      x.negative = false → s.val ≤ 38 → ExpLogAccuracySpec.LogContract x s) := by
  have p : ExpLogScalarKernels.Premises :=
    ⟨align, comparison, carry, borrow, WordDivisionTraversal.divide,
      padding align.rPosition zeros, absDiff, fromU32, mulCarry, isGe, scaleOf⟩
  exact ⟨ExpLogScalarKernels.expKernelContract ⟨p, firstMut⟩, ExpLogScalarKernels.logKernelContract ⟨p, digits, unsignedAbs⟩⟩

theorem leaves
    (search : ∀ it : WordIter, it.i = 0 →
      ∀ i rest₀, rPositionModel it = .ok (i, rest₀) → ∃ rest, extractedRPosition it = .ok (i, rest))
    (multiply : AggregateDigitStreamSpec.Premise)
    (zeros : @TrailingZerosContract exactPrimitives)
    (firstMut : FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut) :
    NormalizeFromLeaves.Leaves := by
  exact ⟨search, multiply, zeros, WordDivisionTraversal.divide,
    fun W => WordDivisionModel.separate_of_traversal (ext := exactPrimitives) W rfl, firstMut⟩

theorem normalize
    (search : ∀ it : WordIter, it.i = 0 →
      ∀ i rest₀, rPositionModel it = .ok (i, rest₀) → ∃ rest, extractedRPosition it = .ok (i, rest))
    (multiply : AggregateDigitStreamSpec.Premise)
    (zeros : @TrailingZerosContract exactPrimitives)
    (firstMut : FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut)
    (view : ∀ words : alloc.vec.Vec U64, ∃ back,
      feelite_decnum.alloc.vec.Vec.as_mut_slice alloc.alloc.Global words = .ok (words.slice, back))
    (words : alloc.vec.Vec U64) (used : Usize) (e : I128) (negative : Bool)
    (inside : used.val ≤ words.val.length) (trimmed : NonzeroEnd (words.val.take used.val))
    (range : DistanceFits e.val) :
    ∃ result raw, fixed_exact.normalized.normalize_words words used e negative = .ok result ∧
      fixed_exact.normalized.normalize
        (fixed_exact.normalized.WideNormalization.Insts.Feelite_decnumFixed_exactNormalizedNormalization
          alloc.vec.VecU64.Insts.Feelite_decnumFixed_exactNormalizedNormalizationBuffer)
        ⟨words, used⟩ e negative = .ok raw ∧
      result = (match raw with | .Ok d => .Ok (DivisionSpec.toFixed d) | .Err e => .Err e) ∧
      Stored (normalizeInputValue (wordsValue (words.val.take used.val)) e negative) raw ∧
      WidthCanonical raw := by
  obtain ⟨result, raw, run, rawRun, resultEq, stored, width⟩ :=
    NormalizeFromLeaves.normalize_words_stored search zeros multiply firstMut
      view words used e negative inside trimmed range
  exact ⟨result, raw, run, rawRun, resultEq, stored, width⟩

theorem fixed
    (search : ∀ it : WordIter, it.i = 0 →
      ∀ i rest₀, rPositionModel it = .ok (i, rest₀) → ∃ rest, extractedRPosition it = .ok (i, rest))
    (multiply : AggregateDigitStreamSpec.Premise)
    (zeros : @TrailingZerosContract exactPrimitives)
    (firstMut : FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut)
    (n : Uint256) (e : I128) (negative : Bool) (range : DistanceFits e.val) :
    ∃ result,
      fixed_exact.normalized.normalize Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization
        n e negative = .ok result ∧
      Stored (DivisionProof.normalizationValue n e negative) result :=
  NormalizeFromLeaves.normalize_fixed_stored (leaves search multiply zeros firstMut)
    n e negative range

end Feelite.DivisionResults

#print axioms Feelite.DivisionResults.interval
#print axioms Feelite.DivisionResults.drop
#print axioms Feelite.DivisionResults.padding
#print axioms Feelite.DivisionResults.expLog
#print axioms Feelite.DivisionResults.leaves
#print axioms Feelite.DivisionResults.normalize
#print axioms Feelite.DivisionResults.fixed
