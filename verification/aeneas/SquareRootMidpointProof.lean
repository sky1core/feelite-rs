import SquareRootMidpointReady
import SquareRootMidpointDirect
import SquareRootMidpointChoice
import SquareRootMidpointRestoreJoin
import SquareRootMidpointJoin

namespace Feelite.SquareRootMidpoint

open SquareRootMidpointSpec

theorem statement : Statement := composed restore ready direct choice

#print axioms feelite_decnum.fixed_sqrt.restoring_root_into
#print axioms feelite_decnum.payload.integer_words
#print axioms feelite_decnum.payload.compare_equal_width
#print axioms feelite_decnum.round.half_even_increment
#print axioms satisfiable
#print axioms ready
#print axioms direct
#print axioms choice
#print axioms restore
#print axioms statement

end Feelite.SquareRootMidpoint
