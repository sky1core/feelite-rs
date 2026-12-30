import SumSpanRejectionSpec
import SumGroupsSeparate

namespace Feelite.SumSpanRejection

open SumSpanRejectionSpec
open SumGroupsSpec (kept)
open private output_origin from SumGroupsSeparate

theorem dominance : DominanceStatement := by
  intro small lead gs os outputs apart bound
  induction outputs with
  | nil =>
    constructor <;> intro a tail eq <;> cases eq
  | @cons g a gs os produced outputs ih =>
    obtain ⟨headApart, tailApart⟩ := List.pairwise_cons.mp apart
    rw [List.flatten_cons, List.length_append] at bound
    obtain ⟨tailScaled, afterTailScaled⟩ := ih tailApart ((Nat.le_add_left ..).trans bound)
    by_cases empty : a.words.val = []
    · have keptCons : kept (a :: os) = kept os := by
        unfold kept
        rw [List.filter_cons_of_neg]
        simp [empty]
      rw [keptCons]
      exact ⟨tailScaled, afterTailScaled⟩
    · have keptCons : kept (a :: os) = a :: kept os := by
        have nonempty := List.isEmpty_eq_false_iff.mpr empty
        unfold kept
        rw [List.filter_cons_of_pos]
        simp [nonempty]
      have headBefore : ∀ b ∈ kept os, ∀ x ∈ g, x.exponent.val + 98 ≤ b.exponent.val := by
        intro b member x inG
        have ⟨inOutputs, keepB⟩ := List.mem_filter.mp member
        have nonempty : b.words.val ≠ [] := by
          intro emptyB
          simp [emptyB] at keepB
        obtain ⟨h, inGroups, origin⟩ := output_origin outputs inOutputs
        obtain ⟨y, inH, exponent⟩ := origin nonempty
        rw [exponent]
        exact headApart h inGroups x inG y inH
      rw [keptCons]
      refine ⟨lead small g a (kept os) produced empty ((Nat.le_add_right ..).trans bound)
        headBefore tailScaled, ?_⟩
      intro b rest eq
      rw [← (List.cons.inj eq).2]
      exact tailScaled

end Feelite.SumSpanRejection
