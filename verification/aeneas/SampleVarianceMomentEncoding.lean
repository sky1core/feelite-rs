import SampleVarianceMomentSpec
import AggregateDecimalDownshiftPrefix

namespace Feelite.SampleVarianceMoment

open SampleVarianceMomentSpec
open Aeneas Aeneas.Std
open SumDecimalAlignmentSpec (Words)
open DivisionCorePremises (encodeWords encodeWords_length wordsValue wordsValue_encode)
open DivisionProof (words_nil words_zero)

theorem encoding : EncodingStatement := by
  intro drop a w bound fits
  have width : 2 * w + 2 < slot w := by
    unfold slot
    omega
  let padded : Words := Slice.from (encodeWords (2 * w + 2) a) (by
    rw [encodeWords_length]
    exact width.le.trans fits)
  have paddedValue : wordsValue padded.val = a := by
    rw [Slice.from_val, wordsValue_encode _ _ bound]
  obtain ⟨used, _, trimmed⟩ := AggregateDecimalDownshift.used_correct drop padded
  let canonical : Words := Slice.from (padded.val.take used.val) (by
    rw [List.length_take_of_le trimmed.1]
    exact trimmed.1.trans padded.property)
  have canonicalWords : canonical.val = padded.val.take used.val := Slice.from_val _ _
  have value : wordsValue canonical.val = a := by
    rw [canonicalWords, trimmed.value, paddedValue]
  have lastNonzero : ∀ word, canonical.val.getLast? = some word → word.val ≠ 0 := by
    rw [canonicalWords]
    exact trimmed.2.2
  refine ⟨canonical, value, ?_, ?_, lastNonzero⟩
  · rw [canonicalWords, List.length_take_of_le trimmed.1]
    have usedBound := trimmed.1
    rw [Slice.from_val, encodeWords_length] at usedBound
    exact usedBound.trans_lt width
  · constructor
    · intro empty
      rw [empty, words_nil] at value
      exact value.symm
    · intro zero
      cases last : canonical.val.getLast? with
      | none => exact List.getLast?_eq_none_iff.mp last
      | some word =>
        have wordZero := (words_zero _).mp (value.trans zero) word (List.mem_of_getLast? last)
        exact (lastNonzero word last ((UScalar.eq_equiv ..).mp wordZero)).elim

end Feelite.SampleVarianceMoment
