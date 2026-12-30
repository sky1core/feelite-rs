import SampleVarianceMomentPlan
import SampleVarianceMomentMeasure
import SampleVarianceMomentRow
import SampleVarianceMomentProfile
import SampleVarianceMomentPairs
import SampleVarianceMomentFold
import SampleVarianceMomentExact
import SampleVarianceMomentBounds
import SampleVarianceMomentEncoding
import SampleVarianceMomentReady
import SampleVarianceMomentJoin

namespace Feelite.SampleVarianceMoment

open SampleVarianceMomentSpec

theorem profile : ProfileStatement := buildProfile measure row

theorem statement : Statement :=
  composed basis profile pair_identity fold_correct exact_moments bounds denominator encoding ready

#print axioms feelite_decnum.wide.mean.exponent_gap
#print axioms feelite_decnum.payload.integer_words
#print axioms feelite_decnum.wide.mean.decimal_alignment_steps
#print axioms feelite_decnum.wide.mean.limb_workspace.scale_into
#print axioms satisfiable
#print axioms basis
#print axioms denominator
#print axioms measure
#print axioms row
#print axioms profile
#print axioms pair_identity
#print axioms fold_correct
#print axioms exact_moments
#print axioms bounds
#print axioms encoding
#print axioms ready
#print axioms ready_with_division
#print axioms statement

end Feelite.SampleVarianceMoment
