import SignedSumAccumulatorSpec

namespace Feelite.SignedSumAccumulator

open SignedSumAccumulatorSpec
open Aeneas Aeneas.Std
open feelite_decnum

private theorem finish (words : Coeff) (exponent : I64) (negative : Bool)
    (normal : Normal words.val) :
    ∃ out, wide.mean.finish_mean_coefficient words exponent negative = .ok out ∧
      canonical out exponent ∧ signed out.words.val out.negative = signed words.val negative := by
  by_cases empty : words.val = []
  · refine ⟨⟨words, 0#i64, false⟩, ?_, ⟨normal, ?_⟩, ?_⟩
    · cases negative <;>
        simp [wide.mean.finish_mean_coefficient, wide.from_owned_wide_words,
          alloc.vec.Vec.is_empty, empty, Std.bind_ok]
    · rw [ite_eq_left empty]
      exact ⟨rfl, rfl⟩
    · simp only [empty, signed, DivisionProof.words_nil, Nat.cast_zero, neg_zero, ite_self]
  · have positive : 0 < words.val.length := List.length_pos_iff.mpr empty
    have one : (1#usize).val = 1 := rfl
    obtain ⟨last, sub, lastVal, _⟩ := DivisionProof.checked
      (Usize.sub_spec (x := words.len) (y := 1#usize) (by
        rw [one, alloc.vec.Vec.len_val]
        exact positive))
    have lastIndex : last.val = words.val.length - 1 := by
      simpa only [one, alloc.vec.Vec.len_val] using lastVal
    have inBounds : last.val < words.val.length := by omega
    obtain ⟨word, index, wordEq⟩ :=
      DivisionProof.checked (alloc.vec.Vec.index_usize_spec words last inBounds)
    have lastWord : words.val.getLast? = some word := by
      rw [List.getLast?_eq_getElem?, ← lastIndex, List.getElem?_eq_getElem inBounds, wordEq]
    have nonzero := normal word lastWord
    refine ⟨⟨words, exponent, negative⟩, ?_, ⟨normal, by rw [ite_eq_right empty]⟩, rfl⟩
    have notEmpty : words.val.length ≠ 0 := Nat.ne_of_gt positive
    cases negative <;>
      simp [wide.mean.finish_mean_coefficient, wide.from_owned_wide_words, alloc.vec.Vec.is_empty,
        notEmpty, Std.bind_ok, sub, alloc.vec.Vec.index_slice_index, index, nonzero, massert]

theorem aligned : AddStatement := by
  intro contracts lhs exponent rhs lhsNormal rhsNormal lhsLength rhsLength exponentAligned
  obtain ⟨negative, words, add, normal, sum⟩ :=
    contracts.add lhs.words lhs.negative rhs lhsNormal rhsNormal lhsLength rhsLength
  obtain ⟨out, result, canonicalOut, valueOut⟩ := finish words exponent negative normal
  have move : feelite_decnum.core.mem.take
      (feelite_decnum.alloc.vec.Vec.Insts.CoreDefaultDefault U64) words =
        .ok (words, SignedSumAccumulatorSpec.empty) := by
    change moveVector freshVector words = _
    rw [contracts.fresh]
    exact contracts.take words
  have assertion : massert
      ((decide (lhs.words.val.length = 0)) || (lhs.exponent = exponent)) = .ok () := by
    apply (massert_ok _).2
    rcases exponentAligned with empty | equal
    · simp [empty]
    · simp [equal]
  refine ⟨out, ?_, canonicalOut, valueOut.trans sum⟩
  change wide.mean.limb_workspace.add_to lhs.words lhs.negative rhs = .ok (negative, words) at add
  simp only [wide.mean.add_aligned_to, alloc.vec.Vec.is_empty, Std.bind_ok, assertion, add]
  change Std.bind (feelite_decnum.core.mem.take
    (feelite_decnum.alloc.vec.Vec.Insts.CoreDefaultDefault U64) words) _ = _
  rw [move, Std.bind_ok]
  exact result

end Feelite.SignedSumAccumulator
