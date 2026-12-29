import SquareRootStorageDecisionGeometry
import SquareRootStorageDecisionRounding
import SquareRootStorageDecisionStorage
import SquareRootStorageDecisionPremises
import SquareRootStorageDecisionJoin

namespace Feelite.SquareRootStorageDecision

open SquareRootStorageDecisionSpec

theorem statement : Statement := composed geometry rounding space storage

#print axioms feelite_decnum.radix_carry.add_one
#print axioms feelite_decnum.fixed_sqrt.store_scaled_root
#print axioms satisfiable
#print axioms geometry
#print axioms rounding
#print axioms space
#print axioms storage
#print axioms statement

end Feelite.SquareRootStorageDecision
