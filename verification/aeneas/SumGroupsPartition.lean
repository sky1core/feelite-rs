import SumGroupsSpec

namespace Feelite.SumGroups

open SumGroupsSpec

private theorem ordered_head {x : Decimal} {xs : Group} (ordered : Ordered (x :: xs))
    {y : Decimal} (member : y ∈ x :: xs) : x.exponent.val ≤ y.exponent.val := by
  rcases List.mem_cons.mp member with rfl | member
  · exact Int.le_refl _
  · exact (List.pairwise_cons.mp ordered).1 y member

theorem partition : PartitionStatement := by
  intro xs ordered
  induction xs with
  | nil => exact ⟨[], rfl, by simp, .nil⟩
  | cons x xs ih =>
    obtain ⟨before, sorted⟩ := List.pairwise_cons.mp ordered
    obtain ⟨gs, flat, bands, apart⟩ := ih sorted
    cases gs with
    | nil =>
      have empty : xs = [] := flat.symm
      subst xs
      exact ⟨[[x]], rfl, by simp [SumBandFoldSpec.Band], by simp⟩
    | cons g gs =>
      obtain ⟨nonempty, band⟩ := bands g (by simp)
      cases g with
      | nil => exact (nonempty rfl).elim
      | cons y ys =>
        have head : xs = y :: (ys ++ gs.flatten) := flat.symm
        have yMember : y ∈ xs := by rw [head]; simp
        have xy := before y yMember
        by_cases near : y.exponent.val ≤ x.exponent.val + 97
        · refine ⟨(x :: y :: ys) :: gs, congrArg (List.cons x) flat, ?_, ?_⟩
          · intro g member
            rcases List.mem_cons.mp member with rfl | member
            · exact ⟨by simp, ⟨⟨xy, near⟩, band⟩⟩
            · exact bands g (List.mem_cons_of_mem _ member)
          · obtain ⟨firstApart, laterApart⟩ := List.pairwise_cons.mp apart
            refine List.pairwise_cons.mpr ⟨?_, laterApart⟩
            intro g member z zMember w wMember
            rcases List.mem_cons.mp zMember with rfl | zMember
            · exact Int.le_trans (Int.add_le_add_right xy 98)
                (firstApart g member y (by simp) w wMember)
            · exact firstApart g member z zMember w wMember
        · have gap : x.exponent.val + 98 ≤ y.exponent.val := by omega
          refine ⟨[x] :: (y :: ys) :: gs, congrArg (List.cons x) flat, ?_, ?_⟩
          · intro g member
            rcases List.mem_cons.mp member with rfl | member
            · exact ⟨by simp, trivial⟩
            · exact bands g member
          · refine List.pairwise_cons.mpr ⟨?_, apart⟩
            intro g member z zMember w wMember
            have zx : z = x := List.mem_singleton.mp zMember
            subst z
            have wMember' : w ∈ y :: (ys ++ gs.flatten) :=
              List.mem_flatten_of_mem member wMember
            have sorted' : Ordered (y :: (ys ++ gs.flatten)) := head ▸ sorted
            exact Int.le_trans gap (ordered_head sorted' wMember')

end Feelite.SumGroups
