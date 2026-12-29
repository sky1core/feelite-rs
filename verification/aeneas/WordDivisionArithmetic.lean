import WordDivisionAgreement
import NormalizeDivisionReference.NormalizeWordDivision
import NormalizeExtractedBridge

namespace Feelite.LinkedArithmetic

open Aeneas Aeneas.Std
open WordDivisionModel
open NormalizeExtractedBridge (exactPrimitives)

theorem normalization_division
    (w out : Slice U64) (d : U64)
    (pos : 0 < w.val.length) (bound : w.val.length ≤ 8) (size : w.val.length ≤ out.val.length)
    (power : ∃ k : ℕ, 0 < k ∧ k ≤ 19 ∧ d.val = 10 ^ k) :
    ∃ r q written,
      divWordModel w d = .ok (r, q) ∧
      feelite_decnum.div_word.div_word_in_place w d = .ok (r, q) ∧
      feelite_decnum.div_word.div_word w d out = .ok (r, written) ∧
      written.val.length = out.val.length ∧ written.val.take w.val.length = q.val := by
  obtain ⟨t, dest, separate, length, val, lt⟩ := (separate_of_traversal (ext := exactPrimitives) 8 rfl) w out d pos bound power size
  obtain ⟨r, q, call, len, value, rem⟩ := (normalizationWidth_of_correspondence (ext := exactPrimitives) 8 WordDivisionTraversal.agrees) w d pos bound power
  obtain ⟨same, first⟩ := prefix_agrees len value rem size length val lt
  exact ⟨r, q, dest, model_result len value rem, call, same ▸ separate, length, first⟩

end Feelite.LinkedArithmetic

#print axioms Feelite.LinkedArithmetic.normalization_division
