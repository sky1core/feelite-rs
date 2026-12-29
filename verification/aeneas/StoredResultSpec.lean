import DivisionNormalizeCanonical

namespace Feelite.StoredResultSpec

open DivisionCorePremises (NormalizeResult)
open DivisionSpec (FitsStorage exactValue toFixed)

/-- A stored result has the exact `value` in the representation without
padding; a refusal means that `value` does not fit storage. -/
def Stored (value : ℚ) (result : NormalizeResult) : Prop :=
  match result with
  | .Ok stored => exactValue (toFixed stored) = value ∧ DivisionNormalizeCanonical.Canonical (toFixed stored)
  | .Err .Unrepresentable => ¬ FitsStorage value

end Feelite.StoredResultSpec
