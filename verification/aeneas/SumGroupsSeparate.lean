import SumGroupsSpec

namespace Feelite.SumGroups

open SumGroupsSpec
open feelite_decnum.wide (Wide)

private theorem output_origin {gs : List Group} {os : List Wide} {a : Wide}
    (outputs : Outputs gs os) (member : a ∈ os) : ∃ g ∈ gs, Origin g a := by
  induction outputs with
  | nil => simp at member
  | @cons g out _ _ produced _ ih =>
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨g, List.mem_cons_self, produced.2.2⟩
      · obtain ⟨h, inTail, origin⟩ := ih member
        exact ⟨h, List.mem_cons_of_mem g inTail, origin⟩

theorem separate : SeparateStatement := by
  intro gs os outputs apart
  unfold Separated kept
  apply List.pairwise_filter.mpr
  induction outputs with
  | nil => exact List.Pairwise.nil
  | @cons g a _ _ produced tail ih =>
      obtain ⟨headApart, tailApart⟩ := List.pairwise_cons.mp apart
      refine List.pairwise_cons.mpr ⟨?_, ih tailApart⟩
      intro b member keepA keepB
      have nonemptyA : a.words.val ≠ [] := by
        intro empty
        simp [empty] at keepA
      have nonemptyB : b.words.val ≠ [] := by
        intro empty
        simp [empty] at keepB
      obtain ⟨h, inTail, origin⟩ := output_origin tail member
      obtain ⟨x, inG, expA⟩ := produced.2.2 nonemptyA
      obtain ⟨y, inH, expB⟩ := origin nonemptyB
      rw [expA, expB]
      exact headApart h inTail x inG y inH

end Feelite.SumGroups
