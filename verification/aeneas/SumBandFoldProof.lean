import SumBandFoldBorrow
import SumBandFoldPlan
import SumBandFoldSize
import SumBandFoldGrowth
import SumBandFoldMerge
import SumBandFoldProgress
import SumBandFoldChain
import SumBandFoldFinish
import SumBandFoldJoin

namespace Feelite.SumBandFold

open SumBandFoldSpec

theorem statement : Statement :=
  composed borrow plan size growth merge progress fold_correct finish

#print axioms feelite_decnum.wide.borrow_fixed_wide
#print axioms feelite_decnum.wide.WideRead.coefficient_words
#print axioms feelite_decnum.wide.WideRead.signed_words
#print axioms feelite_decnum.wide.Wide.read
#print axioms feelite_decnum.wide.Wide.coefficient_words
#print axioms satisfiable
#print axioms borrow
#print axioms plan
#print axioms size
#print axioms growth
#print axioms merge
#print axioms progress
#print axioms fold_correct
#print axioms finish
#print axioms statement

end Feelite.SumBandFold
