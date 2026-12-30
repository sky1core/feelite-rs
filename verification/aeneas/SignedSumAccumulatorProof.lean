import SignedSumAccumulatorLex
import SignedSumAccumulatorOrder
import SignedSumAccumulatorAdd
import SignedSumAccumulatorPremises
import SignedSumAccumulatorCompose

namespace Feelite.SignedSumAccumulator

open SignedSumAccumulatorSpec

theorem ordering : OrderStatement := order_correct lexical shorter

theorem statement : Statement := composed aligned

#print axioms feelite_decnum.wide.mean.limb_workspace.signed_order
#print axioms feelite_decnum.wide.mean.add_aligned_to
#print axioms lexical
#print axioms satisfiable
#print axioms ordering
#print axioms aligned
#print axioms statement

end Feelite.SignedSumAccumulator
