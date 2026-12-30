import Aeneas

namespace Feelite.RoundedPowerExtracted

open Aeneas.Std

/-- Contract of `core` for `i32::from(u8)`: the conversion keeps the value. -/
def WidenFor (convert : U8 → Result I32) : Prop :=
  ∀ x : U8, ∃ y, convert x = .ok y ∧ y.val = (x.val : ℤ)

/-- The zero-extending cast satisfies the contract. -/
theorem widen_model : WidenFor fun x => .ok (UScalar.hcast .I32 x) := by
  intro x
  refine ⟨UScalar.hcast .I32 x, rfl, ?_⟩
  rw [UScalar.hcast_val_eq]
  have h := U8.lt_succ_max x
  change x.val < 256 at h
  change Int.bmod (x.val : Int) (2 ^ 32) = _
  rw [Int.bmod_eq_of_le] <;> omega

end Feelite.RoundedPowerExtracted
