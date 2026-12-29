import ExpLogKernelDischargedPremises
import SignedSumAccumulatorLex
import LimbDigitCount

namespace Feelite.ExpLogKernelDigitCount

open Aeneas Aeneas.Std
open feelite_decnum feelite_decnum.fixed_exp_log
open DivisionSpec (FixedExactDecimal coefficientValue)
open TranscendentalIntervalKernelSpec (Combine Multiply MulAdd IsGe)
open TranscendentalIntervalGuard (FirstMutEmpty)
open LogIntervalKernelSpec (UnsignedAbs)
open LimbDigitCount (BitWidth)

theorem narrow (align : SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted)
    (iterator : IteratorOrder.IteratorCmpPremise
      @feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default) :
    DivisionLimbQuotientNarrow.CmpRPosition :=
  ⟨DivisionWordOrder.premise iterator (SignedSumAccumulator.reference core.cmp.OrdU64), fun it start _ => align.rPosition it start⟩

open ExpLogKernelDischargedPremises (PremisesWithProvedWordDivision)

def LogKernelContractWithProvedDigits : Prop :=
  PremisesWithProvedWordDivision → BitWidth LimbDigitsCall.core.num.U64.bit_width →
    UnsignedAbs core.num.I128.unsigned_abs → ∀ (x : FixedExactDecimal) (s : DecimalScale),
    coefficientValue x.coefficient ≠ 0 → x.negative = false → s.val ≤ 38 → ExpLogAccuracySpec.LogContract x s

theorem logKernelContractWithProvedDigits : LogKernelContractWithProvedDigits :=
  fun p bitWidth abs => ExpLogKernelDischargedPremises.logKernelContractWithProvedWordDivision p
    (LimbDigitCount.decimal_digits (narrow p.align p.iterator) p.fromU32 bitWidth).1 abs

end Feelite.ExpLogKernelDigitCount

#print axioms Feelite.ExpLogKernelDigitCount.narrow
#print axioms Feelite.ExpLogKernelDigitCount.logKernelContractWithProvedDigits
