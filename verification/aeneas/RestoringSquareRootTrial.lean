import RestoringSquareRootSpec
import DivisionWordProofs

namespace Feelite.RestoringSquareRoot

open Aeneas Aeneas.Std
open RestoringSquareRootSpec
open DivisionCorePremises (wordsValue radix)
open DivisionProof (checked words_append words_replicate_zero)
open feelite_decnum

theorem trial_correct (root trial : Words) (hlen : root.val.length < trial.val.length) :
    ∃ out : Words, (do
      let (s, put) ← core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice U64) trial { «end» := Slice.len root }
      let copied ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s root
      let trial1 := put copied
      let (s2, put2) ← core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice U64) trial1 { start := Slice.len root }
      let zeros ← core.slice.Slice.fill core.clone.CloneU64 s2 0#u64
      Result.ok (put2 zeros)) = Result.ok out ∧
      out.val.length = trial.val.length ∧ wordsValue out.val = wordsValue root.val := by
  have prefixBound : (Slice.len root).val ≤ trial.length := by
    rw [Slice.len_val]
    exact Nat.le_of_lt hlen
  obtain ⟨⟨s, put⟩, hprefix, _, hs, hput⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      ⟨Slice.len root⟩ trial prefixBound)
  obtain ⟨copied, hcopy, copiedEq⟩ := checked
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU64 s root
      (hs.trans (Slice.len_val root)))
  subst copied
  have copiedLength : (put root).val.length = trial.val.length := by
    rw [hput, List.length_setSlice!]
  have copiedPrefix : (put root).val.take root.val.length = root.val := by
    rw [hput]
    simp only [List.setSlice!, Nat.sub_zero, min_eq_left (Nat.le_of_lt hlen),
      List.take_length, Nat.zero_add, List.take_zero, List.nil_append, List.take_left]
  have suffixBound : (Slice.len root).val ≤ (put root).length := by
    change (Slice.len root).val ≤ (put root).val.length
    rw [copiedLength]
    exact prefixBound
  obtain ⟨⟨s2, put2⟩, hsuffix, _, hs2, hput2⟩ := checked
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec
      ⟨Slice.len root⟩ (put root) suffixBound)
  obtain ⟨zeros, hfill, hzlen, hzval⟩ := checked
    (core.slice.Slice.fill.spec core.clone.CloneU64 s2 0#u64
      ((WP.spec_ok _).2 rfl))
  have zerosLength : zeros.val.length = (put root).val.length - root.val.length := by
    change zeros.length = (put root).length - root.length
    rw [hzlen, hs2, Slice.len_val]
  have suffixEnd : root.val.length + zeros.val.length = (put root).val.length := by
    rw [zerosLength, Nat.add_sub_of_le (by simpa only [Slice.len_val] using suffixBound)]
  have outWords : (put2 zeros).val = root.val ++ zeros.val := by
    rw [hput2, Slice.len_val]
    simp only [List.setSlice!, min_eq_left (le_of_eq zerosLength), List.take_length,
      copiedPrefix, suffixEnd, List.drop_length, List.append_nil]
  refine ⟨put2 zeros, ?_, ?_, ?_⟩
  · rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hprefix, Std.bind_ok]
    change Std.bind (core.slice.Slice.copy_from_slice core.marker.CopyU64 s root) _ = _
    rw [hcopy, Std.bind_ok]
    change Std.bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut
      ⟨Slice.len root⟩ (put root)) _ = _
    rw [hsuffix, Std.bind_ok]
    change Std.bind (core.slice.Slice.fill core.clone.CloneU64 s2 0#u64) _ = _
    rw [hfill, Std.bind_ok]
  · rw [hput2, List.length_setSlice!, copiedLength]
  · rw [outWords, hzval, words_append, words_replicate_zero, Nat.mul_zero, Nat.add_zero]

end Feelite.RestoringSquareRoot
