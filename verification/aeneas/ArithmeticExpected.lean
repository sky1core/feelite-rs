import BoundarySpec
import DecimalStorage

namespace Feelite.NestedArithmetic

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage

noncomputable section

abbrev Expected := Except (Span × Operation) ℚ

def negate : Expected → Expected
  | .error first => .error first
  | .ok q => .ok (-q)

open scoped Classical in
def binary (span : Span) (o : Operation) : Expected → Expected → Expected
  | .error first, _ => .error first
  | .ok _, .error first => .error first
  | .ok x, .ok y =>
    let q := combined o x y
    if Fits 76 q then .ok q else .error (span, o)

end
end Feelite.NestedArithmetic
