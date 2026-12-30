import ExpLogKernelPremises
import ExpLogLimbMultiplication
import EqualWidthFromWords

namespace Feelite.ExpLogScalarKernels

open Aeneas Aeneas.Std
open feelite_decnum
open TranscendentalIntervalKernelSpec (DivideWord IsGe)
open TranscendentalIntervalGuard (FirstMutEmpty)
open LogIntervalKernelSpec (Digits UnsignedAbs)
open RadixCombineChecked (CarryWord BorrowWord)

structure Premises : Prop where
  align : SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted
  comparison : SignedSumAccumulatorSpec.Comparison
  carry : CarryWord core.num.U64.carrying_add
  borrow : BorrowWord core.num.U64.borrowing_sub
  divideWord : DivideWord div_word.div_word_in_place
  padding : DecimalPadding.RemovesZeros DivisionSpec.coefficientValue
    decimal_factors.Uint256.remove_decimal_padding
  absDiff : ∀ x y : I64, ∃ z, core.num.I64.abs_diff x y = .ok z ∧
    z.val = (x.val - y.val).natAbs
  fromU32 : ∀ x : U32, ∃ z, I64.Insts.CoreConvertFromU32.from x = .ok z ∧ z.val = (x.val : ℤ)
  mulCarry : feelite_decnum.MulCarryContract
  isGe : IsGe core.cmp.Ordering.is_ge
  scaleOf : ∀ x : U8, ∃ y, I32.Insts.CoreConvertFromU8.from x = .ok y ∧ y.val = (x.val : ℤ)

structure ExpPremises : Prop extends Premises where
  firstMut : FirstMutEmpty core.slice.Slice.first_mut

structure LogPremises : Prop extends Premises where
  digits : Digits decimal_limb.Uint256.digits
  unsignedAbs : UnsignedAbs core.num.I128.unsigned_abs

theorem Premises.toKernel (p : Premises) : ExpLogAccuracySpec.Premises where
  align := p.align
  comparison := p.comparison
  combine := EqualWidthFromWords.combineFromWords p.carry p.borrow
  divideWord := p.divideWord
  padding := p.padding
  absDiff := p.absDiff
  fromU32 := p.fromU32
  multiply := ExpLogLimbMultiplication.mulActive p.mulCarry
  mulAdd := ExpLogLimbMultiplication.mulAdd p.mulCarry
  isGe := p.isGe
  scaleOf := p.scaleOf

#print axioms Premises.toKernel

end Feelite.ExpLogScalarKernels
