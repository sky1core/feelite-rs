import SumBandFoldSpec
import SumDecimalAlignmentInto

namespace Feelite.SumBandFold

open SumBandFoldSpec
open Aeneas Aeneas.Std
open SignedSumAccumulatorSpec (signed)
open DivisionSpec (exactValue)
open DivisionProof (checked coefficient_words slice_array_val uint256_length)
open feelite_decnum
open private used_correct from SumDecimalAlignmentInto

theorem borrow : BorrowStatement := by
  intro contracts x
  obtain ⟨used, hUsed, hTrim⟩ := used_correct contracts x.coefficient.to_slice
  have hFits : used.val ≤ x.coefficient.to_slice.length := hTrim.1
  rw [slice_array_val] at hTrim
  obtain ⟨words, hIndex, hPrefix, _⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨used⟩
      x.coefficient.to_slice hFits)
  change words.val = x.coefficient.to_slice.val.slice 0 used.val at hPrefix
  rw [slice_array_val, List.slice_zero_j] at hPrefix
  have hArrayIndex : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U64)) x.coefficient ⟨used⟩ =
      .ok words := hIndex
  have hBorrow : wide.borrow_fixed_wide x = .ok ⟨words, x.exponent, x.negative⟩ := by
    simp only [wide.borrow_fixed_wide, Std.lift, Std.bind_ok, hUsed, hArrayIndex]
  refine ⟨⟨words, x.exponent, x.negative⟩, hBorrow, rfl, rfl, rfl, rfl,
    ⟨used, hUsed, hTrim, hPrefix⟩, ?_, ?_, ?_⟩
  · rw [hPrefix]
    exact hTrim.2.2
  · rw [hPrefix, List.length_take, Nat.min_eq_left hTrim.1]
    exact hTrim.1.trans_eq (uint256_length x.coefficient)
  · unfold signed exactValue
    rw [hPrefix, hTrim.value, coefficient_words]

end Feelite.SumBandFold
