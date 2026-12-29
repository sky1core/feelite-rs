import SampleVarianceMomentSpec

namespace Feelite.SampleVarianceMoment

open Aeneas.Std
open SampleVarianceMomentSpec
open DivisionSpec (FixedExactDecimal coefficientValue)

private theorem peak (b : I64) (ys : List FixedExactDecimal)
    (valid : ∀ x ∈ ys, ∃ k, Row b x k) :
    ∃ w, (∀ x ∈ ys, ∃ k, Row b x k ∧ k ≤ w) ∧
      ((ys = [] ∧ w = 0) ∨ ∃ x ∈ ys, Row b x w) := by
  induction ys with
  | nil => exact ⟨0, by simp, Or.inl ⟨rfl, rfl⟩⟩
  | cons x ys ih =>
    obtain ⟨k, row⟩ := valid x List.mem_cons_self
    obtain ⟨w, bounded, witness⟩ := ih fun y hy => valid y (List.mem_cons_of_mem x hy)
    refine ⟨max k w, ?_, Or.inr ?_⟩
    · intro y mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ⟨k, row, le_max_left ..⟩
      · obtain ⟨j, r, hj⟩ := bounded y tail
        exact ⟨j, r, le_trans hj (le_max_right ..)⟩
    · by_cases h : w ≤ k
      · exact ⟨x, List.mem_cons_self, by rwa [max_eq_left h]⟩
      · rcases witness with ⟨_, rfl⟩ | ⟨y, hy, r⟩
        · exact (h (Nat.zero_le k)).elim
        · exact ⟨y, List.mem_cons_of_mem x hy, by rwa [max_eq_right (le_of_not_ge h)]⟩

theorem buildProfile (measure : MeasureStatement) (row : RowStatement) : ProfileStatement := by
  intro contracts xs b basis
  apply peak
  intro x hx
  have low := basis.1 x hx
  have nz : coefficientValue x.coefficient ≠ 0 := by
    simpa using (List.mem_filter.mp hx).2
  obtain ⟨w, measured⟩ := measure contracts.2.2.1 b x low nz
  exact ⟨w, row contracts.1 b x w low measured⟩

end Feelite.SampleVarianceMoment
