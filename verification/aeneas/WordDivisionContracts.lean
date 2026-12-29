import WordDivisionModel
import DivisionCorePremises
import NormalizeWordDivision

namespace Feelite.WordDivisionModel

theorem division_of_correspondence {f : DivWordFn} (h : Corresponds f) : DivisionCorePremises.DivWordPremise f := by
  intro words d len hd
  obtain ⟨r, q, run, hlen, heq, rem⟩ := euclidean_of_correspondence h words d
    (by rcases hd with h | h <;> omega)
  exact ⟨r, q, run, hlen.trans len, heq, rem⟩

#print axioms division_of_correspondence
#print axioms normalizationWidth_of_correspondence

end Feelite.WordDivisionModel
