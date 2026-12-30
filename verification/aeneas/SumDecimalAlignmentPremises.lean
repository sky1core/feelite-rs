import SumDecimalAlignmentSpec

namespace Feelite.SumDecimalAlignment

open Aeneas.Std
open SumDecimalAlignmentSpec
open DivisionCorePremises (mapOrModel rPositionModel)

private def firstModel (s : Words) : Result (Option U64 × (Option U64 → Words)) :=
  .ok (s.val.head?, s.set_opt 0#usize)

theorem satisfiable : Satisfiable := by
  obtain ⟨d, h, _⟩ := DivisionCorePremises.premisesJointlySatisfiable
  refine ⟨⟨rPositionModel, mapOrModel, d.carryingMulAdd, firstModel⟩,
    ⟨fun _ _ _ rest h => ⟨rest, h⟩, ⟨rfl, fun _ _ => rfl⟩, h.carryingMulAdd, ?_⟩⟩
  intro s x xs hs
  refine ⟨s.set_opt 0#usize, ?_, ?_⟩
  · simp only [firstModel, hs, List.head?_cons]
  · intro y
    rw [Slice.set_opt_val_eq, hs]
    rfl

end Feelite.SumDecimalAlignment
