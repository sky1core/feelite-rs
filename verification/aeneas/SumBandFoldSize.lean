import SumBandFoldSpec
import SumDecimalAlignmentProof

namespace Feelite.SumBandFold

open Aeneas Aeneas.Std
open SumBandFoldSpec

theorem size : SizeStatement := by
  intro contracts v p work rhs scratch prepared
  by_cases zeroShift : p.right_shift = 0#u64
  · rw [SignedSumAccumulatorSpec.Prepared, ite_eq_left zeroShift] at prepared
    rw [prepared]
    exact Nat.le_add_right ..
  have room := scratch (fun h => zeroShift ((UScalar.eq_equiv _ _).2 h))
  obtain ⟨_, out, aligned, outLength, _⟩ :=
    SumDecimalAlignment.statement contracts v.words p.right_shift work room.ge
  rw [SignedSumAccumulatorSpec.Prepared, ite_eq_right zeroShift] at prepared
  obtain ⟨u, back, run, fits, rhsWords⟩ := prepared
  have same : back = out := congrArg Prod.snd (Result.ok_injective (run.symm.trans aligned))
  calc
    rhs.val.length = u.val := by rw [rhsWords, List.length_take_of_le fits]
    _ ≤ back.val.length := fits
    _ = needed v p := by rw [same, outLength, room]

end Feelite.SumBandFold
