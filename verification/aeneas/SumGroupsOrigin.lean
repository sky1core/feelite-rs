import SumGroupsSpec

namespace Feelite.SumGroups

open SumGroupsSpec
open feelite_decnum.wide (Wide)

private theorem reachOrigin {i : Nat} {a out : Wide} {g : Group}
    (path : Reach i a g out) (outNonempty : out.words.val ≠ []) :
    (a.words.val ≠ [] ∧ out.exponent = a.exponent) ∨
      ∃ x ∈ g, out.exponent = x.exponent := by
  induction g generalizing i a with
  | nil =>
    change out = a at path
    subst out
    exact Or.inl ⟨outNonempty, rfl⟩
  | cons x xs ih =>
    simp only [Reach] at path
    rcases path with ⟨v, p, work, rhs, z, plan, _, edge, next⟩
    rcases ih (i := i + 1) (a := z) next with ⟨zNonempty, outExponent⟩ | ⟨y, hy, outExponent⟩
    · have aligned := edge.canonical.2
      rw [ite_eq_right zNonempty] at aligned
      have base := plan.base
      by_cases aEmpty : a.words.val = []
      · rw [ite_eq_left aEmpty] at base
        exact Or.inr ⟨x, List.mem_cons.mpr (Or.inl rfl),
          outExponent.trans (aligned.trans (base.trans plan.view.exponent))⟩
      · rw [ite_eq_right aEmpty] at base
        exact Or.inl ⟨aEmpty, outExponent.trans (aligned.trans base)⟩
    · exact Or.inr ⟨y, List.mem_cons.mpr (Or.inr hy), outExponent⟩

theorem origin : OriginStatement := by
  intro g out path outNonempty
  rcases reachOrigin path outNonempty with ⟨nonempty, _⟩ | source
  · exact (nonempty rfl).elim
  · exact source

end Feelite.SumGroups
