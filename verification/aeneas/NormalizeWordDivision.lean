import NormalizeOuter
import SeparateTraversal

namespace Feelite.WordDivisionModel

open Aeneas Aeneas.Std

variable {ext : DecimalNormalizeExtract.ExternalFunctions}

theorem separate_of_traversal (W : Nat) (link : ext.divideSeparate = SeparateDivision.div_word) :
    @DecimalNormalization.SeparateDivContractFor ext W := by
  rintro w out d _ _ ⟨k, _, _, power⟩ fit
  obtain ⟨r, q, run, len, value, bound, _⟩ :=
    _root_.Feelite.SeparateTraversal.euclidean w out d
      (_root_.Feelite.WordDivisionModel.pow10_positive power) fit
  refine ⟨r, q, ?_, len, value, bound⟩
  change ext.divideSeparate w d out = _
  rw [link]
  exact run

theorem normalizationWidth_of_correspondence (W : Nat)
    (h : _root_.Feelite.WordDivisionModel.Corresponds ext.divideInPlace) :
    @DecimalNormalization.InPlaceDivContractFor ext W := by
  rintro words d _ _ ⟨k, _, _, hd⟩
  exact _root_.Feelite.WordDivisionModel.euclidean_of_correspondence h words d
    (_root_.Feelite.WordDivisionModel.pow10_positive hd)

end Feelite.WordDivisionModel
