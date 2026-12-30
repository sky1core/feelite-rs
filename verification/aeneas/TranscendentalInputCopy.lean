import TranscendentalInputSpec
import DivisionWordProofs

namespace Feelite.TranscendentalInput

open Aeneas Aeneas.Std
open TranscendentalInputSpec (CoefficientStatement)
open DivisionProof (checked coefficient_words slice_array_val uint256_slice_length
  words_append words_replicate_zero)
open feelite_decnum.fixed_exp_log (interval_coefficient)

theorem coefficient_correct : CoefficientStatement := by
  intro x
  let zero := Array.repeat 7#usize 0#u64
  let s := x.coefficient.to_slice
  have slen : s.val.length = 4 := uint256_slice_length x.coefficient
  obtain ⟨⟨dest, back⟩, hz, _, hd, hback⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      ⟨4#usize⟩ zero.to_slice (by decide +kernel))
  have index : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U64)) zero ⟨4#usize⟩ =
      .ok (dest, Array.from_slice zero ∘ back) := by
    unfold core.array.Array.index_mut
    change Std.bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
      ⟨4#usize⟩ zero.to_slice) _ = _
    rw [hz, Std.bind_ok]
    rfl
  obtain ⟨copied, run, eq⟩ := checked
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU64 dest s
      (by change dest.length = s.length; rw [hd]; exact slen.symm))
  subst copied
  let out := Array.from_slice zero (back s)
  have content : out.val = x.coefficient.val ++ List.replicate 3 0#u64 := by
    have restore := hback s
    rw [slice_array_val, Array.repeat_val] at restore
    have len : (back s).val.length = (7#usize).val := by
      simp [restore, List.length_setSlice!]
    rw [Array.from_slice_val _ _ len, restore, List.setSlice!, Nat.sub_zero,
      Nat.zero_add, List.take_zero, List.nil_append, min_eq_left (by rw [slen]; decide),
      List.take_length, List.drop_replicate, slen, show s.val = x.coefficient.val from
        slice_array_val x.coefficient]
    rfl
  refine ⟨out, ?_, ?_⟩
  · simp only [interval_coefficient, Std.lift, Std.bind_ok]
    change Std.bind (core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U64)) zero ⟨4#usize⟩) _ = _
    rw [index, Std.bind_ok]
    change Std.bind (core.slice.Slice.copy_from_slice core.marker.CopyU64 dest s) _ = _
    rw [run, Std.bind_ok]
    rfl
  · rw [content, words_append, words_replicate_zero, Nat.mul_zero,
      Nat.add_zero, coefficient_words]

end Feelite.TranscendentalInput
