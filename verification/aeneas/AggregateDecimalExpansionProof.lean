import AggregateDecimalExpansionExpand
import AggregateDecimalExpansionStop
import AggregateDecimalExpansionChoice
import AggregateDecimalExpansionCarry
import AggregateDecimalExpansionReject
import AggregateDecimalExpansionJoin

namespace Feelite.AggregateDecimalExpansion

open AggregateDecimalExpansionSpec

theorem statement : Statement := composed expand first carry choice reject

#print axioms feelite_decnum.fixed_division.mean_quotient.decimal_digit_words
#print axioms feelite_decnum.fixed_division.mean_quotient.append_stream_digit
#print axioms feelite_decnum.radix_carry.add_one
#print axioms feelite_decnum.round.half_even_increment
#print axioms AggregateDigitStream.satisfiable
#print axioms expand
#print axioms termination
#print axioms first
#print axioms choice
#print axioms carry
#print axioms reject
#print axioms statement

end Feelite.AggregateDecimalExpansion
