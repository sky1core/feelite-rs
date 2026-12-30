import SumBandFoldSpec
import SignedSumAccumulatorLex
import SignedSumAccumulatorPremises

namespace Feelite.SumBandFold

open SumBandFoldSpec
open SignedSumAccumulatorSpec (signed)
open DivisionCorePremises (encodeWords encodeWords_length wordsValue wordsValue_encode)
open private natAbs_signed sum_fits from SignedSumAccumulatorPremises

theorem growth : GrowthStatement := by
  intro a b c x y z normal sum
  let width := max a.length b.length + 1
  let magnitude := (signed a x + signed b y).natAbs
  have resultValue : wordsValue c = magnitude := by
    dsimp only [magnitude]
    rw [← sum, natAbs_signed]
  have encodedValue : wordsValue (encodeWords width magnitude) = magnitude :=
    wordsValue_encode width magnitude (sum_fits a b x y)
  apply Nat.le_of_not_gt
  intro tooLong
  have encodedShorter : (encodeWords width magnitude).length < c.length := by
    rw [encodeWords_length]
    exact tooLong
  exact (Nat.ne_of_lt (SignedSumAccumulator.shorter normal encodedShorter))
    (encodedValue.trans resultValue.symm)

end Feelite.SumBandFold
