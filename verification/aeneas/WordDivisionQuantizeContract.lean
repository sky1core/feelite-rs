import WordDivisionModel
import DecimalQuantizationPremises

namespace Feelite.WordDivisionModel
open Aeneas Aeneas.Std

theorem quantization_of_correspondence {f : DivWordFn} (h : Corresponds f) : DecimalQuantizationPremises.DivWordPremise f := by
  rintro words d _ _ ⟨k, _, _, hd⟩
  exact euclidean_of_correspondence h words d (pow10_positive hd)

#print axioms quantization_of_correspondence

end Feelite.WordDivisionModel
