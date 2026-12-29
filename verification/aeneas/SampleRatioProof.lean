import SampleRatioScaled
import SampleRatioScaling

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

theorem traced (p : Premises) : SampleRatioCompose.tracedAtScale :=
  SampleRatioScaled.traced p.mean p.prepare
    SampleRatioScaling.statement

theorem statement (p : Premises) : SampleRatioCompose.targetAtScale sample_ratio :=
  SampleRatioScaled.statement p.mean p.prepare
    SampleRatioScaling.statement

#print axioms statement

end Feelite.SampleRatio
