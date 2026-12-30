import SampleVarianceMomentSpec
import DivisionNormalize

namespace Feelite.SampleVarianceMoment

open SampleVarianceMomentSpec
open DivisionSpec (decimalValue exactValue)
open DivisionProof (decimalValue_eq)

theorem exact_moments : ExactStatement := by
  intro pair_statement xs b st sum_eq squares_eq
  obtain ⟨pairs_nonneg, pairs_eq⟩ := pair_statement (xs.map exactValue)
  have pairwise : (xs.length : ℚ) * squares xs - total xs ^ 2 =
      pairs (xs.map exactValue) := by
    simpa only [List.length_map, List.map_map, Function.comp_def, total, squares]
      using pairs_eq.symm
  have scaled_difference :
      (difference xs.length st : ℚ) * (10 : ℚ) ^ (2 * b.val) =
        pairs (xs.map exactValue) := by
    rw [← pairwise, ← sum_eq, ← squares_eq, decimalValue_eq, decimalValue_eq]
    simp only [difference, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_pow]
    rw [two_mul b.val, zpow_add₀ (by decide : (10 : ℚ) ≠ 0)]
    ring
  have scale_pos : 0 < (10 : ℚ) ^ (2 * b.val) := zpow_pos (by decide) _
  have product_nonneg : 0 ≤
      (difference xs.length st : ℚ) * (10 : ℚ) ^ (2 * b.val) :=
    scaled_difference.symm ▸ pairs_nonneg
  have difference_nonneg : 0 ≤ difference xs.length st := by
    exact_mod_cast nonneg_of_mul_nonneg_left product_nonneg scale_pos
  refine ⟨sum_eq, squares_eq, sub_nonneg.mp difference_nonneg, pairwise, ?_⟩
  dsimp only
  rw [decimalValue_eq, Int.toNat_of_nonneg difference_nonneg]
  by_cases coefficient_zero : (difference xs.length st).toNat = 0
  · have difference_zero : difference xs.length st = 0 := by omega
    rw [outputExp, ite_eq_left coefficient_zero, difference_zero]
    simpa only [difference_zero, Int.cast_zero, zero_mul] using scaled_difference
  · rw [outputExp, ite_eq_right coefficient_zero]
    exact scaled_difference

end Feelite.SampleVarianceMoment
