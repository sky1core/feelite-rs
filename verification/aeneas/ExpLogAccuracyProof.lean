import ExpLogAccuracySpec
import ExpLogKernelPremises
import TranscendentalIntervalKernelAssemble
import TranscendentalIntervalKernelBoundary
import LogIntervalKernelAssemble
import LogIntervalKernelSeries
import LogIntervalKernelLoop
import LogIntervalKernelRound
import ExpLogExactness

/-!
Proof of the finite-decimal clause of the kernel contracts: the true value of `exp` is
rational only at zero and that of `log` only at one, where the kernels return it exactly.
-/

namespace Feelite.ExpLogAccuracyProof

open Aeneas Aeneas.Std
open DivisionSpec (FixedExactDecimal coefficientValue exactValue decimalValue)
open ExpLogKernelPremises (discardContracts)
open ExpLogAccuracySpec (ExpPremises LogPremises)
open feelite_decnum
open feelite_decnum.fixed_exp_log

theorem expKernelContract : ExpLogAccuracySpec.ExpKernelContract := by
  intro premises x s scale
  have p : TranscendentalIntervalKernelFinal.Premises :=
    ⟨discardContracts premises.align premises.divideWord, premises.align, premises.comparison,
      premises.combine, premises.divideWord, premises.absDiff, premises.fromU32,
      premises.multiply, premises.mulAdd, premises.isGe, premises.firstMut, premises.scaleOf⟩
  exact ExpLogExactness.expContract x s
    (TranscendentalIntervalKernelAssemble.sound_of_separated p premises.padding TranscendentalIntervalKernelBoundary.separated x s scale)

theorem logKernelContract : ExpLogAccuracySpec.LogKernelContract := by
  intro premises x s nonzero sign scale
  have p : LogIntervalKernelFinal.Premises :=
    ⟨discardContracts premises.align premises.divideWord, premises.align, premises.comparison,
      premises.combine, premises.divideWord, premises.padding, premises.absDiff, premises.fromU32,
      premises.multiply, premises.mulAdd, premises.isGe, premises.digits, premises.unsignedAbs,
      premises.scaleOf⟩
  exact ExpLogExactness.logContract x s nonzero sign
    (LogIntervalKernelAssemble.sound_of_parts p LogIntervalKernelSeries.logMantissa LogIntervalKernelLoop.halve1
      LogIntervalKernelLoop.halve2 LogIntervalKernelRound.roundLog x s nonzero sign scale)

#print axioms expKernelContract
#print axioms logKernelContract

end Feelite.ExpLogAccuracyProof
