import SquareRootStorageDecisionSpec

namespace Feelite.SquareRootStorageDecision

open SquareRootStorageDecisionSpec
open DivisionCorePremises (radix wordsValue wordsValue_lt)

theorem rounding : RoundingStatement := by
  intro n den root rem e d r b sticky direct
  cases e
  · simp only [SquareRootMidpointSpec.Direct, Bool.false_eq_true, ite_false] at direct
    obtain ⟨ext, ord, inc, padded, compared, _, _, _, decision, nearest⟩ := direct
    exact ⟨inc, ⟨ext, ord, padded, compared, decision⟩, nearest⟩
  · exact ⟨false, rfl, direct⟩

theorem space : SpaceStatement := by
  intro input root lengths squared
  let width := root.val.length - 1
  have inputWidth : input.val.length ≤ width * 2 := by
    dsimp [width]
    omega
  have nextWidth : width < root.val.length := by
    dsimp [width]
    omega
  have squareBound : wordsValue root.val ^ 2 < (radix ^ width) ^ 2 := by
    rw [← pow_mul]
    exact squared.trans_lt ((wordsValue_lt input.val).trans_le
      (Nat.pow_le_pow_right (by decide) inputWidth))
  have rootBound : wordsValue root.val < radix ^ width := by
    by_contra! tooLarge
    exact (Nat.not_lt_of_ge (Nat.pow_le_pow_left tooLarge 2)) squareBound
  exact Nat.lt_of_le_of_lt rootBound (Nat.pow_lt_pow_right (by decide) nextWidth)

end Feelite.SquareRootStorageDecision
