import RestoringSquareRootSpec

namespace Feelite.RestoringSquareRoot

open Aeneas Aeneas.Std
open DivisionCorePremises (wordsValue wordsValue_lt encodeWords encodeWords_length wordsValue_encode
  rPositionModel mapOrModel cmpRevWords CombineFn)
open RestoringSquareRootSpec

private def difference : CombineFn := fun a b _ =>
  let n := wordsValue a.val - wordsValue b.val
  .ok (false, Slice.from (encodeWords a.val.length n) (by
    rw [encodeWords_length]
    exact a.property))

private def model : Dependencies where
  rPosition := rPositionModel
  mapOr := mapOrModel
  intoIter := core.slice.Slice.iter_mut
  iterCmp := cmpRevWords
  orderingEq := fun a b => .ok (decide (a = b))
  subtract := difference

theorem satisfiable : Satisfiable := by
  refine ⟨model, ?_⟩
  constructor
  · intro _ _ _ rest h; exact ⟨rest, h⟩
  · exact ⟨rfl, fun _ _ => rfl⟩
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intro a b _ hle
    change ∃ out, difference a b .Subtract = .ok (false, out) ∧ _
    unfold difference
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [Slice.from_val, encodeWords_length]
    · rw [Slice.from_val, wordsValue_encode, Nat.sub_add_cancel hle]
      exact lt_of_le_of_lt (Nat.sub_le ..) (wordsValue_lt _)

end Feelite.RestoringSquareRoot
