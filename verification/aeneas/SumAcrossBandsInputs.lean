import SumAcrossBandsSpec
import SumGroupsJoin

namespace Feelite.SumAcrossBands

open SumAcrossBandsSpec
open SumGroupsSpec (Group Outputs Produced Separated kept)
open SumBandFoldSpec (cap)
open feelite_decnum.wide (Wide)
open private group_length from SumGroupsJoin

private theorem group_count_le_flatten (gs : List Group) (nonempty : ∀ g ∈ gs, g ≠ []) :
    gs.length ≤ gs.flatten.length := by
  induction gs with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    have head := List.length_pos_iff.mpr (nonempty g List.mem_cons_self)
    have tail := ih (fun h hh => nonempty h (List.mem_cons_of_mem g hh))
    rw [List.length_cons, List.flatten_cons, List.length_append]
    exact Nat.add_comm 1 gs.length ▸ Nat.add_le_add head tail

private theorem produced_of_mem {gs : List Group} {os : List Wide} {b : Wide}
    (outputs : Outputs gs os) (member : b ∈ os) : ∃ g ∈ gs, Produced g b := by
  induction outputs with
  | nil => cases member
  | @cons g out _ _ produced _ ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨g, List.mem_cons_self, produced⟩
    · obtain ⟨h, inGroups, produced⟩ := ih member
      exact ⟨h, List.mem_cons_of_mem g inGroups, produced⟩

theorem inputs : InputsStatement := by
  intro n d gs os partition bound outputs separated span
  have groupsBound := (group_count_le_flatten gs (fun g hg => (partition.2.1 g hg).1)).trans bound
  refine ⟨(List.length_filter_le _ os).trans (outputs.length_eq ▸ groupsBound), ?_, ?_⟩
  · intro b member
    obtain ⟨inOutputs, keep⟩ := List.mem_filter.mp member
    obtain ⟨g, inGroups, produced⟩ := produced_of_mem outputs inOutputs
    have valid := produced.2.1.1
    have capBound : cap g.length ≤ cap n := by
      unfold cap
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 7 ((group_length inGroups).trans bound)) 4
    refine ⟨valid.1, ?_, valid.2.1.trans capBound⟩
    intro empty
    simp [empty] at keep
  · apply List.Pairwise.imp_of_mem (p := separated)
    intro a b inKeptA inKeptB gap
    change a.exponent.val + 98 ≤ b.exponent.val at gap
    exact ⟨(Int.le_add_of_nonneg_right (by decide : (0 : Int) ≤ 98)).trans gap,
      span a inKeptA b inKeptB⟩

end Feelite.SumAcrossBands
