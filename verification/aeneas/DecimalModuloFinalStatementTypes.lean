import DecimalModuloSpec
import DecimalModuloPremises

namespace Feelite.DecimalModuloFinalStatementTypes

open Feelite.DecimalModuloSpec
open Feelite.DecimalModuloPremises (Contracts)

theorem storedFits (x : FixedExactDecimal) : FitsCoefficient (exactValue x) := by
  have h := Feelite.DecimalModuloPremises.wordsValue_lt x.coefficient.val
  change coefficientValue x.coefficient < (2 ^ 64 : Nat) ^ x.coefficient.val.length at h
  rw [x.coefficient.property] at h
  refine ⟨if x.negative then -(coefficientValue x.coefficient : Int)
      else (coefficientValue x.coefficient : Int), x.exponent.val, ?_, rfl⟩
  cases x.negative <;> simpa using h

private theorem successIff (a b : FixedExactDecimal) (result : RawModuloResult)
    (allowed : AllowedResult a b (resultView result)) :
    isSuccess result = true ↔
      exactValue b ≠ 0 ∧ FitsCoefficient (requiredRemainder (exactValue a) (exactValue b)) := by
  cases result with
  | Ok stored =>
    change exactValue b ≠ 0 ∧ exactValue (toFixed stored) =
      requiredRemainder (exactValue a) (exactValue b) at allowed
    exact ⟨fun _ => ⟨allowed.1, allowed.2 ▸ storedFits (toFixed stored)⟩, fun _ => rfl⟩
  | Err error =>
    have noSuccess : isSuccess (.Err error : RawModuloResult) ≠ true := by simp [isSuccess]
    refine ⟨fun h => (noSuccess h).elim, fun h => ?_⟩
    cases error with
    | DivisionByZero => exact (h.1 allowed).elim
    | CoefficientOverflow => exact (allowed.2 h.2).elim

theorem cohortTargetOfTarget (kernel : Kernel) (target : Target kernel) :
    CohortTarget kernel := by
  intro a a' b b' ha hb
  obtain ⟨result, hr, allowed⟩ := target a b
  obtain ⟨result', hr', allowed'⟩ := target a' b'
  refine ⟨result, result', hr, hr', Bool.eq_iff_iff.mpr ?_⟩
  rw [successIff a b result allowed, successIff a' b' result' allowed', ha, hb]

def decimalModulo : Prop :=
  DecimalModuloStatement Contracts

def decimalModuloCohort : Prop :=
  DecimalModuloCohortStatement Contracts

#print axioms storedFits
#print axioms successIff
#print axioms cohortTargetOfTarget
#print axioms decimalModulo
#print axioms decimalModuloCohort

end Feelite.DecimalModuloFinalStatementTypes
