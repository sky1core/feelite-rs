import SumAcrossBandsSpec

namespace Feelite.SumAcrossBands

open SumAcrossBandsSpec

theorem progress : ProgressStatement := by
  intro n d i a b bs p work rhs out safe plan edge
  obtain ⟨lengthBound, _, ⟨good, ordered⟩, ahead⟩ := safe
  obtain ⟨headWithin, tailWithin⟩ := List.pairwise_cons.mp ordered
  refine ⟨?_, edge.valid, ⟨fun c hc => good c (List.mem_cons_of_mem b hc), tailWithin⟩, ?_⟩
  · rw [List.length_cons] at lengthBound
    omega
  · intro c hc
    by_cases outEmpty : out.words.val = []
    · exact Or.inl outEmpty
    · right
      have outExponent : out.exponent = p.exponent := by
        simpa only [ite_eq_right outEmpty] using edge.form.2
      unfold Within
      rw [outExponent]
      have base := plan.base
      by_cases accEmpty : a.words.val = []
      · rw [ite_eq_left accEmpty] at base
        rw [base]
        exact headWithin c hc
      · rw [ite_eq_right accEmpty] at base
        rw [base]
        rcases ahead c (List.mem_cons_of_mem b hc) with empty | within
        · exact (accEmpty empty).elim
        · exact within

end Feelite.SumAcrossBands
