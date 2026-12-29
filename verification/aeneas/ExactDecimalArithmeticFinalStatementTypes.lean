import ExactDecimalArithmeticSpec
import ExactDecimalArithmeticPremises
import ExactDecimalArithmeticSpecEquivalence

namespace Feelite.ExactDecimalArithmeticFinalStatementTypes

open ExactDecimalArithmeticPremises ExactDecimalArithmeticSpec

def arithmetic : Prop := ArithmeticStatement Contracts

def independentWith (premises : Prop) : Prop :=
  premises → ExactDecimalArithmeticSpecIndependent.target (ExactDecimalArithmeticSpecEquivalence.independentKernel (fun op a b => do
    let r ← run op a b
    .ok (resultView r)))

def independent : Prop := independentWith Contracts

def canonical : Prop :=
  Contracts → ∀ op a b, ∃ result, run op a b = .ok result ∧
    ExactDecimalArithmeticPremises.Correct (requiredValue op a b) (resultView result)

def success : Prop :=
  Contracts → ∀ op a b,
    (∃ stored, run op a b = .ok (.Ok stored)) ↔ FitsStorage (requiredValue op a b)

def representation : Prop :=
  Contracts → ∀ op a b op' a' b', requiredValue op a b = requiredValue op' a' b' →
    run op a b = run op' a' b'

end Feelite.ExactDecimalArithmeticFinalStatementTypes
