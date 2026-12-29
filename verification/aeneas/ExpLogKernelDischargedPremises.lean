import ExpLogAccuracyProof
import SignedSumAccumulatorLex
import WordDivisionTraversal

namespace Feelite.ExpLogKernelDischargedPremises

open Aeneas Aeneas.Std
open feelite_decnum
open DivisionSpec (FixedExactDecimal coefficientValue)
open TranscendentalIntervalKernelSpec (Combine Multiply MulAdd IsGe)
open TranscendentalIntervalGuard (FirstMutEmpty)
open LogIntervalKernelSpec (Digits UnsignedAbs)
open ExpLogAccuracySpec (Premises)

structure PremisesWithProvedWordDivision : Prop where
  align : SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted
  iterator : IteratorOrder.IteratorCmpPremise @feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default
  equal : ∀ a b, core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq a b = .ok (decide (a = b))
  combine : Combine radix_carry.combine_equal_width.byOp
  padding : DecimalPadding.RemovesZeros coefficientValue
    decimal_factors.Uint256.remove_decimal_padding
  multiply : Multiply fixed_exact.normalized.mul_active
  mulAdd : MulAdd core.num.U64.carrying_mul_add
  isGe : IsGe core.cmp.Ordering.is_ge
  absDiff : ∀ x y : I64, ∃ z, core.num.I64.abs_diff x y = .ok z ∧
    z.val = (x.val - y.val).natAbs
  fromU32 : ∀ x : U32, ∃ z, I64.Insts.CoreConvertFromU32.from x = .ok z ∧ z.val = (x.val : ℤ)
  scaleOf : ∀ x : U8, ∃ y, I32.Insts.CoreConvertFromU8.from x = .ok y ∧ y.val = (x.val : ℤ)

theorem PremisesWithProvedWordDivision.toKernel (p : PremisesWithProvedWordDivision) :
    Premises :=
  ⟨p.align, SignedSumAccumulator.comparison p.iterator p.equal, p.combine, WordDivisionTraversal.divide,
    p.padding, p.absDiff, p.fromU32, p.multiply, p.mulAdd, p.isGe, p.scaleOf⟩

def ExpKernelContractWithProvedWordDivision : Prop :=
  PremisesWithProvedWordDivision → FirstMutEmpty core.slice.Slice.first_mut →
    ∀ (x : FixedExactDecimal) (s : DecimalScale), s.val ≤ 38 → ExpLogAccuracySpec.ExpContract x s

def LogKernelContractWithProvedWordDivision : Prop :=
  PremisesWithProvedWordDivision → Digits decimal_limb.Uint256.digits →
    UnsignedAbs core.num.I128.unsigned_abs → ∀ (x : FixedExactDecimal) (s : DecimalScale),
    coefficientValue x.coefficient ≠ 0 → x.negative = false → s.val ≤ 38 →
    ExpLogAccuracySpec.LogContract x s

theorem expKernelContractWithProvedWordDivision : ExpKernelContractWithProvedWordDivision :=
  fun p first => ExpLogAccuracyProof.expKernelContract ⟨p.toKernel, first⟩

theorem logKernelContractWithProvedWordDivision : LogKernelContractWithProvedWordDivision :=
  fun p digits abs => ExpLogAccuracyProof.logKernelContract ⟨p.toKernel, digits, abs⟩

#print axioms PremisesWithProvedWordDivision.toKernel
#print axioms expKernelContractWithProvedWordDivision
#print axioms logKernelContractWithProvedWordDivision

end Feelite.ExpLogKernelDischargedPremises
