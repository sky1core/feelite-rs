import SumGroupsPadding
import SumGroupsArrange
import SumGroupsPair
import SumGroupsPartition
import SumGroupsTrace
import SumGroupsOrigin
import SumGroupsSum
import SumGroupsSeparate
import SumGroupsJoin

namespace Feelite.SumGroups

open SumGroupsSpec

theorem statement : Statement :=
  composed padding order terms_correct pair_inputs partition trace origin sum separate

#print axioms feelite_decnum.fixed_exact.normalized.FixedExactDecimal.without_padding
#print axioms feelite_decnum.Uint256.is_zero
#print axioms satisfiable
#print axioms padding
#print axioms convert
#print axioms order
#print axioms terms_correct
#print axioms pair_inputs
#print axioms partition
#print axioms trace
#print axioms origin
#print axioms run
#print axioms outputs
#print axioms sum
#print axioms separate
#print axioms statement

end Feelite.SumGroups
