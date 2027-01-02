import SampleRatioScaled
import SampleRatioScaling
import EqualWidthFromWords

namespace Feelite.SampleRatio

open Aeneas Aeneas.Std
open feelite_decnum
open feelite_decnum.fixed_sqrt.sample_ratio

/-- Premises of the proof of `sample_ratio`. `mean` and `prepare` contain
contracts of `div_word_in_place`, `combine_equal_width`, `normalize_words` and
of the word search of `integer_words`. -/
structure Premises : Prop where
  mean : MeanQuotientRunSpec.Premises
  prepare : ScaledRadicandSpec.Contracts
  nonzero : SampleRatioCompose.NonZero
  carry : RadixCombineChecked.CarryWord core.num.U64.carrying_add
  borrow : RadixCombineChecked.BorrowWord core.num.U64.borrowing_sub

theorem traced (p : Premises) : SampleRatioCompose.tracedAtScale := by
  have restore := p.prepare.1.1
  have comparison : SignedSumAccumulatorSpec.Comparison := by
    refine ⟨?_, restore.orderingEq⟩
    intro a b ha hb length
    rw [SignedSumAccumulator.lexical _ _ length]
    exact restore.iterCmp a b ha hb length
  exact SampleRatioScaled.traced p.mean p.prepare p.nonzero.divisorPositive comparison
    (EqualWidthFromWords.combineFromWords p.carry p.borrow) SampleRatioScaling.statement

theorem statement (p : Premises) : SampleRatioCompose.targetAtScale sample_ratio := by
  intro words n d e scale get inputs
  obtain ⟨out, run, correct⟩ := traced p words n d e scale get inputs
  exact ⟨out, run, SampleRatioCompose.correctAtScale correct⟩

#print axioms statement

end Feelite.SampleRatio
