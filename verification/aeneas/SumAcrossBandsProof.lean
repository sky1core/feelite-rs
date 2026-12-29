import SumAcrossBandsCapacity
import SumAcrossBandsInputs
import SumAcrossBandsPlan
import SumAcrossBandsEdge
import SumAcrossBandsProgress
import SumAcrossBandsChain
import SumAcrossBandsRun
import SumAcrossBandsStart
import SumAcrossBandsJoin

namespace Feelite.SumAcrossBands

open SumAcrossBandsSpec

theorem statement : Statement :=
  composed capacity inputs plan edge progress chain run start

#print axioms feelite_decnum.wide.Wide.read
#print axioms feelite_decnum.wide.mean.right_alignment
#print axioms feelite_decnum.wide.mean.decimal_alignment_steps
#print axioms feelite_decnum.wide.mean.limb_workspace.scale_into
#print axioms feelite_decnum.wide.mean.add_aligned_to
#print axioms satisfiable
#print axioms capacity
#print axioms inputs
#print axioms plan
#print axioms edge
#print axioms progress
#print axioms chain
#print axioms run
#print axioms start
#print axioms statement

end Feelite.SumAcrossBands
