import SampleVarianceMomentSpec

namespace Feelite.SampleVarianceMoment

open SampleVarianceMomentSpec

private theorem head_pairs (x : ℚ) (xs : List ℚ) :
    0 ≤ (xs.map fun y => (x - y) ^ 2).sum ∧
      (xs.map fun y => (x - y) ^ 2).sum =
        (xs.length : ℚ) * x ^ 2 - 2 * x * xs.sum + (xs.map fun y => y ^ 2).sum := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    refine ⟨add_nonneg (sq_nonneg _) ih.1, ?_⟩
    rw [ih.2]
    ring

theorem pair_identity : PairStatement := by
  intro xs
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    obtain ⟨head_nonneg, head_eq⟩ := head_pairs x xs
    simp only [pairs, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    refine ⟨add_nonneg head_nonneg ih.1, ?_⟩
    rw [head_eq, ih.2]
    ring

end Feelite.SampleVarianceMoment
