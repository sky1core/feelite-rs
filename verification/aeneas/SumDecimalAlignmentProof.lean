import SumDecimalAlignmentLoop
import SumDecimalAlignmentInto
import SumDecimalAlignmentShift
import SumDecimalAlignmentPremises

namespace Feelite.SumDecimalAlignment

open SumDecimalAlignmentSpec

theorem statement : Statement := fun c => into c (scaling c)

#print axioms feelite_decnum.wide.mean.limb_workspace.scale_into
#print axioms steps
#print axioms shift
#print axioms exact_value
#print axioms satisfiable
#print axioms scaling
#print axioms statement

end Feelite.SumDecimalAlignment
