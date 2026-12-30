import DecimalRootCaller
import DecimalClassificationProved

namespace Feelite.DecimalRootCaller

open Aeneas Aeneas.Std
open feelite.feelite_decnum.fixed_exact.normalized (FixedExactDecimal)

private theorem classification_contracts (calls : DecimalClassificationProved.Calls) :
    PublicClassificationPremises.Contracts :=
  calls.contracts

theorem stddev_call :
  SampleRatioLeaves.Arithmetic → (PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True) →
  StddevTarget (fun slots span op => Mapped span op slots) := by
  intro arithmetic contracts
  exact stddev_of_contracts arithmetic
    ⟨classification_contracts contracts.classification, contracts.exponent, contracts.branch, contracts.fromResidual⟩

theorem sqrt_call :
  SampleRatioLeaves.Arithmetic →
  (∀ (b : Bool) (v : FixedExactDecimal),
    feelite_decnum.core.bool.Bool.then_some b v = .ok (if b then some v else none)) →
  (PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True) → SqrtTarget RootStorageResult := by
  intro arithmetic someFn contracts
  exact sqrt_of_contracts arithmetic someFn
    ⟨classification_contracts contracts.classification, contracts.exponent, contracts.branch, contracts.fromResidual⟩

end Feelite.DecimalRootCaller

#print axioms Feelite.DecimalRootCaller.stddev_call
#print axioms Feelite.DecimalRootCaller.sqrt_call
