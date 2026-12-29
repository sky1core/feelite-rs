import WordDivisionAgreement
import AggregateDecimalDownshiftProof
import DivisionIndependentTarget

namespace Feelite.WordDivisionDiscard

open Aeneas Aeneas.Std
open feelite_decnum
open DivisionCorePremises (rPositionModel)
open private extractedRPosition from DivisionCorePremises

private theorem words_value (words : List U64) :
    DivisionCorePremises.wordsValue words = WordDivisionModel.wordsValue words := by
  simp only [DivisionCorePremises.wordsValue, WordDivisionModel.wordsValue,
    DivisionCorePremises.radix, WordDivisionModel.radix]

theorem contracts_from_euclidean
    (h : WordDivisionModel.Euclidean div_word.div_word_in_place)
    (search : ∀ it : DivisionCorePremises.WordIter, it.i = 0 →
      ∀ i rest₀, rPositionModel it = .ok (i, rest₀) → ∃ rest, extractedRPosition it = .ok (i, rest))
 :
    AggregateDecimalDownshiftSpec.Contracts := by
  refine ⟨search, ⟨DivisionMapOrDischarged.mapOrHolds none,
    fun i _ => DivisionMapOrDischarged.mapOrHolds (some i)⟩, ?_⟩
  rintro words d _ ⟨k, _, _, power⟩
  obtain ⟨r, q, run, len, value, bound⟩ :=
    h words d (WordDivisionModel.pow10_positive power)
  exact ⟨r, q, run, len, by simpa only [words_value] using value, bound⟩

theorem model_agrees (h : AggregateDecimalDownshiftSpec.Contracts)
    (w : Slice U64) (d : U64) (nonempty : 0 < w.val.length)
    (power : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 19 ∧ d.val = 10 ^ k) :
    div_word.div_word_in_place w d = WordDivisionModel.divWordModel w d := by
  obtain ⟨r, q, run, len, value, bound⟩ := h.division w d nonempty power
  exact run.trans (WordDivisionModel.model_result (w := w) (d := d) len
    (by simpa only [words_value] using value) bound).symm

theorem discard (h : WordDivisionModel.Euclidean div_word.div_word_in_place)
    (search : ∀ it : DivisionCorePremises.WordIter, it.i = 0 →
      ∀ i rest₀, rPositionModel it = .ok (i, rest₀) → ∃ rest, extractedRPosition it = .ok (i, rest))
    (s : AggregateDecimalDownshiftSpec.Words) (p : U128) (hp : 1 ≤ p.val) :
    ∃ out q, decimal_discard.discard s p = .ok (out, q) ∧
      AggregateDecimalDownshiftSpec.Output s.val.length (DivisionCorePremises.wordsValue s.val) p.val out q :=
  AggregateDecimalDownshift.discard (contracts_from_euclidean h search) s p hp

end Feelite.WordDivisionDiscard

#print axioms Feelite.WordDivisionDiscard.contracts_from_euclidean
#print axioms Feelite.WordDivisionDiscard.model_agrees
#print axioms Feelite.WordDivisionDiscard.discard
