import SquareRootMidpointSpec
import RestoringSquareRootProof
import SquareRootScaleGridZero

namespace Feelite.SquareRootMidpoint

open SquareRootMidpointSpec
open Aeneas Aeneas.Std
open DivisionCorePremises (wordsValue)
open RestoringSquareRootSpec (Words ContractsFor extracted)
open feelite_decnum

private theorem compare_words (contracts : ContractsFor extracted) (a b : Words)
    (hLength : a.val.length = b.val.length) :
    payload.compare_equal_width core.cmp.OrdU64 a b =
      .ok (compare (wordsValue a.val) (wordsValue b.val)) := by
  unfold payload.compare_equal_width
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default, Std.bind_ok]
  exact contracts.iterCmp ⟨a, 0⟩ ⟨b, 0⟩ rfl rfl hLength

theorem restore : RestoreStatement := by
  intro contracts input root rem trial hInputs hWidth
  obtain ⟨out, hRun, hCorrect⟩ :=
    RestoringSquareRoot.restoring_correct contracts input root rem trial hInputs
  obtain ⟨used, hUsed, hZero⟩ :=
    SquareRootScaleGrid.count ⟨contracts.rPosition, contracts.mapOr⟩ out.2.1
  have hLength : (out.1.val ++ [0#u64]).length = out.2.1.val.length := by
    rw [List.length_append, List.length_singleton, hCorrect.rootLength,
      hCorrect.remainderLength, hWidth]
  let ext : Words := Slice.from (out.1.val ++ [0#u64])
    (hLength.trans_le out.2.1.property)
  have hExt : ext.val = out.1.val ++ [0#u64] := Slice.from_val _ _
  have hValue : wordsValue ext.val = wordsValue out.1.val := by
    rw [hExt, DivisionProof.words_append, show wordsValue [0#u64] = 0 from rfl,
      Nat.mul_zero, Nat.add_zero]
  refine ⟨out, used, ext, hRun, hCorrect, hUsed, hZero, hExt, ?_⟩
  have hEqual : out.2.1.val.length = ext.val.length := by
    rw [hExt, hLength]
  rw [compare_words contracts out.2.1 ext hEqual, hValue]

end Feelite.SquareRootMidpoint
