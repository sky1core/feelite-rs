import WordDivisionModel
import IntegerProjectionPremises

namespace Feelite.WordDivisionModel
open Aeneas Aeneas.Std

theorem integer_projection_of_correspondence {f : DivWordFn} (h : Corresponds f) : IntegerProjectionPremises.DivWordPremise f := by
  rintro words d _ _ ⟨k, _, _, hd⟩
  exact euclidean_of_correspondence h words d (pow10_positive hd)

#print axioms integer_projection_of_correspondence

end Feelite.WordDivisionModel
