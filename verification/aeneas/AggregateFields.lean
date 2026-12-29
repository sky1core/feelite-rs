import AggregateRestatement
import BoundarySpec

namespace Feelite.AggregateRestatement

open RestatementView
open feelite.number (Number)
open feelite.feelite_decnum.fixed_exact.normalized (FixedExactDecimal)

def FullyClassified (v : StoredValue) : Prop :=
  BoundarySpec.Classified v ∧ (v.2 = .Ok () ↔ DecimalStorage.Fits 38 (toRational v))

def StoredAs (n : Number) (q : ℚ) (canonical : FixedExactDecimal → Prop) : Prop :=
  ∃ v, stored n = v ∧ toRational v = q ∧ BoundarySpec.Classified v ∧ canonical v.1

end Feelite.AggregateRestatement
