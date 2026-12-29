import SumStorage

namespace Feelite.SumStorageSpec

open Aeneas Aeneas.Std feelite_decnum

/-- Store an accumulated sum by forwarding its words, exponent, and sign unchanged.
The entire result, including any rejection, is preserved at this call boundary. -/
def Statement : Prop :=
  ∀ (words : alloc.vec.Vec U64) (exponent : I64) (negative : Bool),
    wide.mean.store_sum (⟨words, exponent, negative⟩ : wide.Wide) =
      fixed_division.mean_quotient.finish words exponent negative

end Feelite.SumStorageSpec

namespace Feelite.SumStorage

theorem forwards : SumStorageSpec.Statement := by
  intro words exponent negative
  rfl

#print axioms forwards

end Feelite.SumStorage
