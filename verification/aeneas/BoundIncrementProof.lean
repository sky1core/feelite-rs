import BoundIncrementLoop

namespace Feelite.BoundIncrementProof

open Aeneas Aeneas.Std Result ControlFlow
open PowerPrefixMultiplySpec BoundIncrementSpec
open feelite_decnum.rounded_power

theorem increment_correct : BoundIncrementSpec.Statement := by
  intro before h
  obtain ⟨⟨s, indexBack⟩, hindex, hsval, hslen, hback⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      ⟨before.len⟩ before.digits h.range.2)
  have hs : s = active before.digits before.len.val := by
    apply Slice.ext
    change s.val = before.digits.val.slice 0 before.len.val at hsval
    simpa only [active, Slice.from_val, List.slice_zero_j] using hsval
  obtain ⟨⟨out, e⟩, hloop, hcorrect⟩ := checked
    (increment_loop_correct before h s hs indexBack hback)
  refine ⟨{ before with digits := out, exp := e },
    (fun future => { before with digits := future.digits }), ?_, hcorrect, ?_⟩
  · simp only [Bound.increment, Slice.index_mut_SliceIndexRangeToUsizeSliceInst,
      hindex, Std.bind_ok, core.slice.Slice.iter_mut, Std.uncurry]
    change Std.bind
      (Bound.increment_loop indexBack (fun it => it.slice) ⟨s, 0⟩ id before.len before.exp)
      _ = _
    rw [hloop, Std.bind_ok]
    simp only [Std.uncurry]
  · intro future
    rfl

end Feelite.BoundIncrementProof
