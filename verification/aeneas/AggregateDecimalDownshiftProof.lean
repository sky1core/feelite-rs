import AggregateDecimalDownshiftPremises
import AggregateDecimalDownshiftDiscard
import AggregateDecimalDownshiftMid
import AggregateDecimalDownshiftRound
import AggregateDecimalDownshiftChoice

namespace Feelite.AggregateDecimalDownshift

open AggregateDecimalDownshiftSpec

theorem statement : Statement := composed discard midpoint nearest

#print axioms feelite_decnum.decimal_discard.discard
#print axioms feelite_decnum.decimal_discard.Discard.midpoint
#print axioms feelite_decnum.round.half_even_increment
#print axioms satisfiable
#print axioms midpoint
#print axioms nearest
#print axioms discard
#print axioms statement

end Feelite.AggregateDecimalDownshift
