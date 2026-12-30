import SumBandFoldSpec

namespace Feelite.SumBandFold

open SumBandFoldSpec

theorem progress : ProgressStatement := by
  intro i a x v p work rhs out y ahead plan edge ordered adjacent
  by_cases outEmpty : out.words.val = []
  · exact Or.inl outEmpty
  · right
    have canonical := edge.canonical
    unfold SignedSumAccumulatorSpec.canonical at canonical
    have outExponent : out.exponent = p.exponent := by
      simpa only [ite_eq_right outEmpty] using canonical.2
    rw [outExponent]
    have base := plan.base
    by_cases accEmpty : a.words.val = []
    · rw [ite_eq_left accEmpty, plan.view.exponent] at base
      rw [base]
      exact ⟨ordered, by omega⟩
    · rw [ite_eq_right accEmpty] at base
      rw [base]
      rcases ahead with empty | ⟨lower, upper⟩
      · exact (accEmpty empty).elim
      · exact ⟨lower.trans ordered, by omega⟩

end Feelite.SumBandFold
