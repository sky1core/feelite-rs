import MeanQuotientStart
import MeanQuotientValue
import MeanQuotientSpace
import MeanQuotientDown
import MeanQuotientUp
import MeanQuotientRefusal
import MeanQuotientJoin

namespace Feelite.MeanQuotient

open MeanQuotientSpec

theorem statement : Statement := composed value empty start space down up refusal

#print axioms feelite_decnum.payload.integer_words
#print axioms feelite_decnum.decimal_discard.discard
#print axioms feelite_decnum.fixed_division.mean_quotient.append_stream_digit
#print axioms feelite_decnum.radix_carry.add_one
#print axioms satisfiable
#print axioms value
#print axioms empty
#print axioms start
#print axioms start_positive
#print axioms start_steps
#print axioms space
#print axioms down
#print axioms up
#print axioms refusal
#print axioms statement

end Feelite.MeanQuotient
