import SumBandFoldSpec

namespace Feelite.SumBandFold

open SumBandFoldSpec
open SignedSumAccumulatorSpec (value)

theorem fold_correct : FoldStatement := by
  intro next progress i a xs
  induction xs generalizing i a with
  | nil =>
    intro _ valid _ _
    change Valid i a ∧ value a = value a + 0
    exact ⟨valid, (add_zero _).symm⟩
  | cons x xs ih =>
    intro bound valid band first
    have ahead := first x xs rfl
    simp only [List.length_cons] at bound
    have stepBound : i < 2 ^ 20 := by omega
    have tailBound : i + 1 + xs.length ≤ 2 ^ 20 := by omega
    obtain ⟨v, p, plan, scratch, edges⟩ := next i a x stepBound valid ahead
    change Step i a x _
    refine ⟨v, p, plan, scratch, ?_⟩
    intro work workFits
    obtain ⟨rhs, out, edge, _⟩ := edges work workFits
    refine ⟨rhs, out, edge, ?_⟩
    have tailBand : Band xs := by
      cases xs with
      | nil => trivial
      | cons y ys => exact band.2
    have tailAhead : ∀ y ys, xs = y :: ys → Ahead (i + 1) out y := by
      intro y ys eq
      subst xs
      exact progress i a x v p work rhs out y ahead plan edge band.1.1 band.1.2
    have countEq : i + 1 + xs.length = i + (x :: xs).length := by
      exact (Nat.add_right_comm i 1 xs.length).trans (Nat.add_assoc i xs.length 1)
    have sumEq : value out + total xs = value a + total (x :: xs) := by
      simp only [edge.exact, total, List.map_cons, List.sum_cons, add_assoc]
    rw [← countEq, ← sumEq]
    exact ih (i + 1) out tailBound edge.valid tailBand tailAhead

end Feelite.SumBandFold
