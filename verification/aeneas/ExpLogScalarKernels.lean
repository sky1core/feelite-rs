import ExpLogScalarPremises
import ExpLogAccuracyProof
import ExpLogRepresentationIndependence

namespace Feelite.ExpLogScalarKernels

open Aeneas Aeneas.Std
open feelite_decnum feelite_decnum.fixed_exp_log
open DivisionSpec (FixedExactDecimal coefficientValue exactValue)

theorem expKernelContract (p : ExpPremises) :
    ∀ (x : FixedExactDecimal) (s : DecimalScale), s.val ≤ 38 →
      ExpLogAccuracySpec.ExpContract x s :=
  ExpLogAccuracyProof.expKernelContract ⟨p.toPremises.toKernel, p.firstMut⟩

theorem logKernelContract (p : LogPremises) :
    ∀ (x : FixedExactDecimal) (s : DecimalScale), coefficientValue x.coefficient ≠ 0 →
      x.negative = false → s.val ≤ 38 → ExpLogAccuracySpec.LogContract x s :=
  ExpLogAccuracyProof.logKernelContract ⟨p.toPremises.toKernel, p.digits, p.unsignedAbs⟩

def ExpSameStatement : Prop :=
  SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted → SignedSumAccumulatorSpec.Comparison →
  TranscendentalIntervalKernelSpec.DivideWord div_word.div_word_in_place → MulCarryContract →
  TranscendentalIntervalGuard.FirstMutEmpty core.slice.Slice.first_mut →
  (∀ x y : I64, ∃ z, core.num.I64.abs_diff x y = .ok z ∧
    z.val = (x.val - y.val).natAbs) →
  ∀ (x y : FixedExactDecimal) (s : DecimalScale), exactValue x = exactValue y →
    decimal_exp x s = decimal_exp y s

theorem expSame : ExpSameStatement :=
  fun align comparison divideWord mulCarry firstMut =>
    ExpLogRepresentationIndependence.expSame align comparison divideWord (ExpLogLimbMultiplication.mulAdd mulCarry) firstMut

theorem logSame (align : SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted)
    (digits : LogIntervalKernelSpec.Digits decimal_limb.Uint256.digits) :
    ∀ (x y : FixedExactDecimal) (s : DecimalScale), coefficientValue x.coefficient ≠ 0 →
      x.negative = false → y.negative = false → exactValue x = exactValue y →
      decimal_log x s = decimal_log y s :=
  ExpLogRepresentationIndependence.logSame align digits

#print axioms expKernelContract
#print axioms logKernelContract
#print axioms expSame
#print axioms logSame

end Feelite.ExpLogScalarKernels
