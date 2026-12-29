import PublicClassificationSpec

/-!
Contract of `PositiveDecimal::new`, which has no body in the Core model.
-/

namespace Feelite.BoundaryPowerPremises

open Aeneas Aeneas.Std
open PublicClassificationSpec (FixedExactDecimal coefficientValue)

abbrev NewFn := FixedExactDecimal → Result (Option FixedExactDecimal)

/-- `new` keeps exactly the decimals that are not negative and have a nonzero coefficient. -/
def NewPremise (f : NewFn) : Prop :=
  ∀ v, f v = .ok (if v.negative = false ∧ coefficientValue v.coefficient ≠ 0 then some v else none)

def PowerContracts : Prop :=
  NewPremise feelite.feelite_decnum.positive_decimal.PositiveDecimal.new

theorem powerPremiseSatisfiable : ∃ f, NewPremise f :=
  ⟨fun v => .ok (if v.negative = false ∧ coefficientValue v.coefficient ≠ 0 then some v else none),
    fun _ => rfl⟩

#print axioms powerPremiseSatisfiable

end Feelite.BoundaryPowerPremises
