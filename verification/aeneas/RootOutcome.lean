import SampleRatioProbe

namespace Feelite.RootOutcome

open Aeneas.Std
open feelite_decnum.fixed_sqrt (FixedSqrtError)
open feelite_decnum.fixed_exact.normalized (FixedExactDecimal)

abbrev Outcome := core.result.Result FixedExactDecimal FixedSqrtError

end Feelite.RootOutcome
