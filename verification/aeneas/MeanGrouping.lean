import MeanKernelProof
import SumGroupsProof

namespace Feelite.MeanGrouping

open Aeneas.Std

theorem alignment (arithmetic : MeanKernelSpec.Extracted) :
    SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted := by
  refine ⟨arithmetic.search, ?_, arithmetic.multiply, ?_⟩
  · exact ⟨rfl, fun _ _ => rfl⟩
  · intro s x xs words
    obtain ⟨put, run, written⟩ := arithmetic.firstMut (T := U64) s
    simp only [words, List.head?_cons] at run written
    refine ⟨put, ?_, ?_⟩
    · change feelite_decnum.core.slice.Slice.first_mut s = _
      exact run
    · intro y
      rw [written y]
      simp [Slice.setAtNat, words]

theorem padding (arithmetic : MeanKernelSpec.Extracted) : SumGroupsSpec.Padding :=
  ⟨NormalizeFromLeaves.padding arithmetic.search arithmetic.zeros, arithmetic.absDiff,
    arithmetic.fromU32⟩

theorem grouping (arithmetic : MeanKernelSpec.Extracted)
    (accumulate : SignedSumAccumulatorSpec.Operations) : SumGroupsSpec.Contracts :=
  ⟨padding arithmetic, alignment arithmetic, accumulate⟩

end Feelite.MeanGrouping

#print axioms Feelite.MeanGrouping.alignment
#print axioms Feelite.MeanGrouping.grouping
