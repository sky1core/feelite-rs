import LogIntervalKernelSpec
import TranscendentalIntervalRoundCases
import RoundedIntervalValue

namespace Feelite.LogIntervalKernelRound

open Aeneas Aeneas.Std
open DivisionSpec (exactValue decimalValue)
open TranscendentalIntervalKernelSpec
open LogIntervalKernelSpec (RoundLogStatement)
open feelite_decnum feelite_decnum.fixed_exp_log

theorem roundLog : RoundLogStatement := by
  intro discard p value scale negative hs0 hs38
  dsimp only
  intro fits
  obtain ⟨stored, run, coeff, exponent, sign⟩ :=
    TranscendentalIntervalRoundCases.roundLogStore discard value scale negative hs0 hs38 fits
  obtain ⟨y, padRun, unchanged⟩ := RoundedIntervalValue.withoutPaddingValue p
    stored (by rw [exponent]; split <;> omega) (by rw [exponent]; split <;> omega)
  exact ⟨y, run.trans padRun, unchanged.trans
    (RoundedIntervalStore.stored_value stored _ scale negative coeff exponent sign)⟩

#print axioms roundLog

end Feelite.LogIntervalKernelRound
