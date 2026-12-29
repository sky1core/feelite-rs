import WordDivisionAgreement
import IntegerProjectionStandardDischarged

namespace Feelite.WordDivisionProjection

open Aeneas Aeneas.Std
open Feelite.ExactComparisonPremiseModels
open Feelite.IntegerProjectionSpec (operand)
open feelite_decnum

private theorem words_value (words : List U64) :
    IntegerProjectionPremises.wordsValue words = WordDivisionModel.wordsValue words := by
  simp only [IntegerProjectionPremises.wordsValue, WordDivisionModel.wordsValue,
    Feelite.NumberMultiply.radix, WordDivisionModel.radix]

theorem from_euclidean (h : WordDivisionModel.Euclidean div_word.div_word_in_place) :
    IntegerProjectionPremises.DivWordPremise div_word.div_word_in_place := by
  rintro words d _ _ ⟨k, _, _, power⟩
  obtain ⟨r, q, run, len, value, bound⟩ :=
    h words d (WordDivisionModel.pow10_positive power)
  exact ⟨r, q, run, len, by simpa only [words_value] using value, bound⟩

theorem model_agrees
    (h : IntegerProjectionPremises.DivWordPremise div_word.div_word_in_place)
    (w : Slice U64) (d : U64) (nonempty : 1 ≤ w.val.length) (width : w.val.length ≤ 4)
    (power : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 19 ∧ d.val = 10 ^ k) :
    div_word.div_word_in_place w d = WordDivisionModel.divWordModel w d := by
  obtain ⟨r, q, run, len, value, bound⟩ := h w d nonempty width power
  exact run.trans (WordDivisionModel.model_result (w := w) (d := d) len
    (by simpa only [words_value] using value) bound).symm

theorem projections :
  ∀ (_search : IntegerProjectionPremises.RPositionPremise IntegerProjectionPremises.extractedRPosition)
    (_mul : IntrinsicPremise feelite.core.num.U64.carrying_mul_add)
    (_firstMut : FirstMutPremise.{0} feelite.core.slice.Slice.first_mut),
    IntegerProjectionFinalStatementTypes.FixedI64Target (fun x => do
      let r ← operand x
      fixed_index.fixed_i64 r) ∧
    (IntegerProjectionPremises.FirstPremise feelite_decnum.core.slice.Slice.first →
      IntegerProjectionFinalStatementTypes.IntegerParityTarget (fun x => do
        let r ← operand x
        fixed_index.integer_parity r)) ∧
    IntegerProjectionFinalStatementTypes.IterationEndpointTarget (fun x => do
      let r ← operand x
      fixed_index.bounded_integer_endpoint r) := by
  intro search mul firstMut
  have p : IntegerProjectionStandardDischarged.RemainingPremises := ⟨search, mul, firstMut⟩
  exact ⟨IntegerProjectionStandardDischarged.fixedI64 p, IntegerProjectionStandardDischarged.integerParity p,
    IntegerProjectionStandardDischarged.iterationEndpoint p⟩

end Feelite.WordDivisionProjection

#print axioms Feelite.WordDivisionProjection.from_euclidean
#print axioms Feelite.WordDivisionProjection.model_agrees
#print axioms Feelite.WordDivisionProjection.projections
