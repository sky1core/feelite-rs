import DivisionCorePremises

namespace Feelite.TranscendentalInputSpec

open Aeneas.Std
open DivisionCorePremises (wordsValue)
open DivisionSpec (coefficientValue FixedExactDecimal)
open feelite_decnum.fixed_exp_log (interval_coefficient)

def CoefficientStatement : Prop :=
  ∀ x : FixedExactDecimal, ∃ w, interval_coefficient x = .ok w ∧
    wordsValue w.val = coefficientValue x.coefficient

def widened (e : I64) : I128 :=
  I128.ofIntCore e.val (by
    have h := e.hBounds
    change -(2 ^ 63 : Int) ≤ e.val ∧ e.val < 2 ^ 63 at h
    change -(2 ^ 127 : Int) ≤ e.val ∧ e.val < 2 ^ 127
    omega)

end Feelite.TranscendentalInputSpec
