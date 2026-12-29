import MeanFinish
import MeanQuotientRunModel
import WordOperationModels
import SumGroupsJoin

namespace Feelite.MeanKernelModel

open Aeneas Aeneas.Std
open DivisionCorePremises (wordsValue rPositionModel)
open DecimalNormalization (trailingModel trailing_correct decimal_pos divInPlace divSeparate
  divInPlace_correct divSeparate_correct)
open private NonZeroWord newModel takeFits
  nonzero_satisfies buffer_satisfies from MeanQuotientRunModel

private def firstMutModel {T : Type} (s : Slice T) : Result (Option T × (Option T → Slice T)) :=
  .ok (s.val.head?, fun change => match change with
    | none => s
    | some x => s.setAtNat 0 x)

theorem satisfiable : MeanKernelSpec.Satisfiable := by
  unfold MeanKernelSpec.Satisfiable
  obtain ⟨⟨_, diff, cast, _, hdiff, hcast⟩, _⟩ := SumGroups.satisfiable
  obtain ⟨multiply, hmul⟩ := AggregateDigitStream.satisfiable
  refine ⟨NonZeroWord, rPositionModel, diff, cast,
    multiply, (fun n => .ok n.1), newModel,
    (fun v _ => .ok v), (fun v n => .ok ⟨Slice.from (v.val.take n.val) (takeFits v n)⟩),
    (fun slice => .ok slice.val.head?),
    fun o => .ok (decide (o = .gt)), fun o => .ok (decide (o = .eq)),
    fun w => .ok (trailingModel w), divInPlace, divSeparate, @firstMutModel, ?_⟩
  exact {
    search := fun _ _ _ rest h => ⟨rest, h⟩
    absDiff := hdiff
    fromU32 := hcast
    multiply := hmul
    nonzero := nonzero_satisfies
    buffer := buffer_satisfies
    isGt := fun _ => rfl
    isEq := fun _ => rfl
    zeros := fun w => ⟨trailingModel w, rfl, trailing_correct w⟩
    divide := divInPlace_correct
    separate := fun words out d _ decimal room =>
      divSeparate_correct words out d (decimal_pos decimal) room
    firstMut := fun _ => ⟨_, rfl, by split <;> intros <;> rfl⟩
  }

theorem satisfiable_with_view :
    ∃ view, MeanKernelSpec.Satisfiable ∧ DivisionExtractedWordProof.WordsViewFor view :=
  ⟨fun v => .ok (alloc.vec.Vec.deref_mut v), satisfiable, MeanFinish.possible⟩

#print axioms satisfiable
#print axioms satisfiable_with_view

end Feelite.MeanKernelModel
