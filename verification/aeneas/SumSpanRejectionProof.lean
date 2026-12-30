import SumSpanRejectionStorage
import SumSpanRejectionGap
import SumSpanRejectionLower
import SumSpanRejectionPair
import SumSpanRejectionSmall
import SumSpanRejectionLead
import SumSpanRejectionDominance
import SumSpanRejectionWide
import SumSpanRejectionJoin

namespace Feelite.SumSpanRejection

open SumSpanRejectionSpec

theorem statement : Statement :=
  composed impossible gap lower decision pair small lead dominance wide_call

#print axioms feelite_decnum.wide.mean.exponent_gap
#print axioms feelite_decnum.wide.Wide.impl.exponent
#print axioms feelite_decnum.wide.Wide.coefficient_words
#print axioms feelite_decnum.fixed_exact.normalized.separated_fixed_sum_cannot_fit
#print axioms feelite_decnum.fixed_exact.normalized.separated_exact_sum_cannot_fit
#print axioms satisfiable
#print axioms impossible
#print axioms gap
#print axioms lower
#print axioms decision
#print axioms pair
#print axioms small
#print axioms lead
#print axioms dominance
#print axioms wide_call
#print axioms statement

end Feelite.SumSpanRejection
