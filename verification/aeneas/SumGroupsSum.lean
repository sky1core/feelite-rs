import SumGroupsSpec

namespace Feelite.SumGroups

open SumGroupsSpec
open SumBandFoldSpec (total)

private theorem total_append (g h : Group) : total (g ++ h) = total g + total h := by
  simp [total]

theorem sum : SumStatement := by
  intro gs os outputs
  induction outputs with
  | nil => simp [kept, subtotalSum, total]
  | @cons g a gs os produced _ ih =>
    obtain ⟨_, valueEq, zeroIff, _⟩ := produced.2.1
    obtain ⟨tailSum, tailEmpty, tailNonzero⟩ := ih
    rw [List.flatten_cons, total_append, List.forall_mem_cons]
    by_cases emptyWords : a.words.val = []
    · have keptCons : kept (a :: os) = kept os := by
        unfold kept
        rw [List.filter_cons_of_neg]
        simp [emptyWords]
      have groupZero := zeroIff.mpr emptyWords
      rw [keptCons]
      refine ⟨?_, tailEmpty.trans (and_iff_right groupZero).symm, tailNonzero⟩
      rw [groupZero, zero_add, tailSum]
    · have keptCons : kept (a :: os) = a :: kept os := by
        have nonempty := List.isEmpty_eq_false_iff.mpr emptyWords
        unfold kept
        rw [List.filter_cons_of_pos]
        simp [nonempty]
      have groupNonzero : total g ≠ 0 := fun zero => emptyWords (zeroIff.mp zero)
      rw [keptCons, List.forall_mem_cons]
      refine ⟨?_, ?_, ⟨⟨emptyWords, ?_⟩, tailNonzero⟩⟩
      · change SignedSumAccumulatorSpec.value a + subtotalSum (kept os) = _
        rw [valueEq, tailSum]
      · simp [groupNonzero]
      · rw [valueEq]
        exact groupNonzero

end Feelite.SumGroups
