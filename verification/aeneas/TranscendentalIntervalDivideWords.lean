import TranscendentalIntervalDivide
import AggregateDecimalDownshiftPrefix

namespace Feelite.TranscendentalIntervalDivideWords

open feelite_decnum
open TranscendentalIntervalDivide (IntegerWords dividedBy_with_integer_words)
open TranscendentalIntervalKernelSpec (DividedByStatement)

theorem integerWords (c : AggregateDecimalDownshiftSpec.Contracts) : IntegerWords payload.integer_words :=
  AggregateDecimalDownshift.used_correct c

theorem dividedBy (c : AggregateDecimalDownshiftSpec.Contracts) : DividedByStatement :=
  dividedBy_with_integer_words (integerWords c)

#print axioms integerWords
#print axioms dividedBy

end Feelite.TranscendentalIntervalDivideWords
