import ArithmeticNormalizeKernel
import NormalizeArithmeticPrimitives
import ExactDecimalArithmeticFinalStatementTypes

namespace Feelite.ExactArithmeticWithNormalization
open Aeneas Aeneas.Std
open ExactDecimalArithmeticPremises ExactDecimalArithmeticSpec
open Feelite.NormalizeExtractedBridge (exactPrimitives)

abbrev RemainingPremises := ArithmeticNormalizeKernel.StandardLibraryContracts

theorem mapOrHolds : MapOrPremise extractedMapOr :=
  ⟨rfl, fun _ _ => rfl⟩

theorem exponentI64 : @DecimalNormalization.I128ToI64Contract exactPrimitives := by
  intro w
  obtain ⟨ok, err⟩ := ExactArithmeticStd.toI64 w
  exact ⟨ok, fun h => ⟨(), err h⟩⟩

theorem exponentU64 : @DecimalNormalization.I128ToU64Contract exactPrimitives :=
  fun w lo hi => (ExactArithmeticStd.toU64 w).1 ⟨lo, hi⟩

def Arithmetic : Prop := ArithmeticStatement RemainingPremises

def Canonical : Prop :=
  RemainingPremises → ∀ op a b, ∃ result, run op a b = .ok result ∧
    Correct (requiredValue op a b) (resultView result)

def Independent : Prop := ExactDecimalArithmeticFinalStatementTypes.independentWith RemainingPremises

def Success : Prop :=
  RemainingPremises → ∀ op a b, (∃ stored, run op a b = .ok (.Ok stored)) ↔
    FitsStorage (requiredValue op a b)

def Representation : Prop :=
  RemainingPremises → ∀ op a b op' a' b', requiredValue op a b = requiredValue op' a' b' →
    run op a b = run op' a' b'

theorem canonical : Canonical := fun p =>
  ExactArithmeticFromWords.canonical (ArithmeticNormalizeKernel.premises p)

theorem arithmetic : Arithmetic := by
  intro p op a b
  obtain ⟨result, run, correct⟩ := canonical p op a b
  exact ⟨result, run, correct.1⟩

theorem independent : Independent := fun p =>
  ExactArithmeticFromWords.independent (ArithmeticNormalizeKernel.premises p)

theorem success : Success := fun p =>
  ExactArithmeticFromWords.success (ArithmeticNormalizeKernel.premises p)

theorem representation : Representation := fun p =>
  ExactArithmeticFromWords.representation (ArithmeticNormalizeKernel.premises p)

#print axioms mapOrHolds
#print axioms exponentI64
#print axioms exponentU64
#print axioms canonical
#print axioms arithmetic
#print axioms independent
#print axioms success
#print axioms representation
end Feelite.ExactArithmeticWithNormalization
