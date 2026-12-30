import AggregateArithmetic
import ExpLogShared
import LimbDigitCount
import TranscendentalInputs

namespace Feelite.ExpLogKernelCalls

open Aeneas Aeneas.Std
open DivisionSpec (FixedExactDecimal coefficientValue exactValue)
open feelite_decnum feelite_decnum.fixed_exp_log
open ExpLogShared (MulCarryNonzero)
open LimbDigitCount (BitWidth)

structure Calls : Prop where
  base : AggregateArithmetic.Calls
  nonzero : MulCarryNonzero
  ge : TranscendentalIntervalKernelSpec.IsGe core.cmp.Ordering.is_ge

structure LogCalls : Prop extends Calls where
  bitWidth : BitWidth LimbDigitsCall.core.num.U64.bit_width
  absolute : LogIntervalKernelSpec.UnsignedAbs core.num.I128.unsigned_abs

theorem countDigits (a : SampleRatioLeaves.Arithmetic)
    (bitWidth : BitWidth LimbDigitsCall.core.num.U64.bit_width) :
    LogIntervalKernelSpec.Digits decimal_limb.Uint256.digits :=
  (LimbDigitCount.decimal_digits (TranscendentalInputs.scans a) a.shared.fromU32 bitWidth).1

theorem premises (c : Calls) : ExpLogScalarKernels.Premises :=
  ExpLogShared.premises (AggregateArithmetic.arithmetic c.base) c.ge c.nonzero

def ExpSameStatement : Prop :=
  AggregateArithmetic.Calls → MulCarryNonzero →
    ∀ (x y : FixedExactDecimal) (s : DecimalScale), exactValue x = exactValue y →
      decimal_exp x s = decimal_exp y s

theorem expSame : ExpSameStatement :=
  fun c => ExpLogShared.expSame (AggregateArithmetic.arithmetic c)

def LogSameStatement : Prop :=
  AggregateArithmetic.Calls → BitWidth LimbDigitsCall.core.num.U64.bit_width →
    ∀ (x y : FixedExactDecimal) (s : DecimalScale), coefficientValue x.coefficient ≠ 0 →
      x.negative = false → y.negative = false → exactValue x = exactValue y →
      decimal_log x s = decimal_log y s

theorem logSame : LogSameStatement :=
  fun c bitWidth =>
    let a := AggregateArithmetic.arithmetic c
    ExpLogShared.logSame a (countDigits a bitWidth)

def ExpContractStatement : Prop :=
  Calls → ∀ (x : FixedExactDecimal) (s : DecimalScale), s.val ≤ 38 → ExpLogAccuracySpec.ExpContract x s

theorem expContract : ExpContractStatement :=
  fun c => ExpLogScalarKernels.expKernelContract
    ⟨premises c, ExpLogShared.firstMut (AggregateArithmetic.arithmetic c.base)⟩

def LogContractStatement : Prop :=
  LogCalls → ∀ (x : FixedExactDecimal) (s : DecimalScale), coefficientValue x.coefficient ≠ 0 →
      x.negative = false → s.val ≤ 38 → ExpLogAccuracySpec.LogContract x s

theorem logContract : LogContractStatement :=
  fun c => ExpLogScalarKernels.logKernelContract ⟨premises c.toCalls, countDigits (AggregateArithmetic.arithmetic c.base) c.bitWidth, c.absolute⟩

end Feelite.ExpLogKernelCalls

#print axioms Feelite.ExpLogKernelCalls.expSame
#print axioms Feelite.ExpLogKernelCalls.logSame
#print axioms Feelite.ExpLogKernelCalls.expContract
#print axioms Feelite.ExpLogKernelCalls.logContract
