import DecimalQuantizationWords
import Mathlib.Tactic.IntervalCases

namespace Feelite.DecimalQuantizationProof

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Feelite.DecimalQuantizationPremises feelite_decnum

theorem small_power10_correct (places : U32) (h : places.val ≤ 19) :
    ∃ divisor, decimal_limb.small_power10 places = .ok divisor ∧
      divisor.val = 10 ^ places.val := by
  obtain ⟨index, hCast, hVal⟩ := result_witness
    (UScalar.cast_inBounds_spec .Usize places (by scalar_tac))
  change index.val = places.val at hVal
  simp only [decimal_limb.small_power10, decimal_limb.WORD_POWERS10, hCast, Std.bind_ok, Array.index_usize,
    Array.getElem?_Usize_eq, Array.make_val, hVal]
  interval_cases hp : places.val <;> simp

theorem divide_used_prefix (contracts : Contracts) (words : Slice U64) (used : Usize)
    (places : U32) (hWidth : words.val.length = 4)
    (hUsed : UsedWords words.val used.val) (hNonzero : used.val ≠ 0)
    (hPlaces : 1 ≤ places.val ∧ places.val ≤ 19) :
    ∃ front back divisor remainder quotient nextUsed,
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U64)
        words { «end» := used } = .ok (front, back) ∧
      decimal_limb.small_power10 places = .ok divisor ∧
      div_word.div_word_in_place front divisor = .ok (remainder, quotient) ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U64)
        (back quotient) { «end» := used } = .ok quotient ∧
      payload.integer_words quotient = .ok nextUsed ∧
      (back quotient).val.length = 4 ∧ UsedWords (back quotient).val nextUsed.val ∧
      wordsValue words.val = wordsValue (back quotient).val * 10 ^ places.val + remainder.val ∧
      remainder.val < 10 ^ places.val := by
  have hUsedLen := hUsed.1
  let range : core.ops.range.RangeTo Usize := { «end» := used }
  have hRange : range.end ≤ words.length := by
    change used.val ≤ words.length
    simpa [Slice.length] using hUsed.1
  obtain ⟨⟨front, back⟩, hIndexMut, hPrefix, hLen, hBack⟩ := result_witness
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec range words hRange)
  change front.val = words.val.slice 0 used.val at hPrefix
  rw [List.slice_zero_j] at hPrefix
  have hPrefixLen : front.val.length = used.val := by
    rw [hPrefix, List.length_take, Nat.min_eq_left hUsed.1]
  obtain ⟨divisor, hDivisor, hPower⟩ := small_power10_correct places hPlaces.2
  obtain ⟨remainder, quotient, hDivision, hQuotLen, hEquation, hRemainder⟩ :=
    (show DivWordPremise div_word.div_word_in_place from contracts.divWordHolds) front divisor (by omega) (by omega)
      ⟨places.val, hPlaces.1, hPlaces.2, hPower⟩
  have hQuotientLen : quotient.val.length = used.val := hQuotLen.trans hPrefixLen
  obtain ⟨nextUsed, hIntegerWords, hNext⟩ :=
    integer_words_correct contracts quotient (by omega) (by omega)
  have hUpdated : (back quotient).val = quotient.val ++ words.val.drop used.val := by
    rw [hBack, List.setSlice!, List.take_zero, List.nil_append, Nat.sub_zero, Nat.zero_add,
      Nat.min_eq_left (by omega), List.take_length, hQuotientLen]
  have hUpdatedLen : (back quotient).val.length = 4 := by
    rw [hUpdated, List.length_append, hQuotientLen, List.length_drop]
    omega
  have hUpdatedPrefix : (back quotient).val.take used.val = quotient.val := by
    rw [hUpdated, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hSuffix : wordsValue (words.val.drop used.val) = 0 := by
    have he := wordsValue_append (words.val.take used.val) (words.val.drop used.val)
    rw [List.take_append_drop, hUsed.2.1] at he
    have hm : radix ^ (words.val.take used.val).length * wordsValue (words.val.drop used.val) = 0 :=
      by omega
    exact (Nat.mul_eq_zero.mp hm).resolve_left (Nat.ne_of_gt (Nat.pow_pos radix_positive))
  have hUpdatedValue : wordsValue (back quotient).val = wordsValue quotient.val := by
    simp [hUpdated, wordsValue_append, hSuffix]
  have hIndexRange : range.end ≤ (back quotient).length := by
    change used.val ≤ (back quotient).length
    simp [Slice.length, hUpdatedLen]
    omega
  obtain ⟨prefixAgain, hIndex, hAgain, _⟩ := result_witness
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      range (back quotient) hIndexRange)
  have hSubslice : prefixAgain = quotient := by
    apply Slice.ext
    exact hAgain.trans (by rw [List.slice_zero_j, hUpdatedPrefix])
  subst prefixAgain
  have hNextLen := hNext.1
  refine ⟨front, back, divisor, remainder, quotient, nextUsed, hIndexMut, hDivisor,
    hDivision, hIndex, hIntegerWords, hUpdatedLen, ?_, ?_, by simpa only [hPower] using hRemainder⟩
  · have hTake : ((back quotient).val.take used.val).take nextUsed.val =
        (back quotient).val.take nextUsed.val := by
      rw [List.take_take, Nat.min_eq_left (by have := hNext.1; omega)]
    refine ⟨by have := hNext.1; omega, ?_, by simpa only [hUpdatedValue] using hNext.2.2⟩
    rw [hUpdatedValue, ← hTake, hUpdatedPrefix, hNext.2.1]
  · rw [hUpdatedValue, ← hPower, ← hEquation, hPrefix, hUsed.2.1]

end Feelite.DecimalQuantizationProof
