import SeparatedSumBandSpec

namespace Feelite.SeparatedSumBand

open Aeneas Aeneas.Std
open feelite_decnum.fixed_exact.normalized
theorem decide_pair (gap : U128) :
    separated_fixed_sum_cannot_fit gap = .ok (decide (78 ≤ gap.val)) := by
  have h : core.num.U128.saturating_add 0#u128 78#u128 = 78#u128 := by
    rw [UScalar.eq_equiv]
    change min (UScalar.max .U128) 78 % (2 ^ UScalarTy.U128.numBits) = 78
    rw [min_eq_right (by scalar_tac)]
    decide
  unfold separated_fixed_sum_cannot_fit separated_exact_sum_cannot_fit
  simp only [h, Std.lift, Std.bind_ok]
  by_cases large : 78 ≤ gap.val
  · have ge : gap ≥ 78#u128 := large
    rw [ite_eq_left ge, decide_eq_true ge, decide_eq_true large]
  · have lt : ¬ gap ≥ 78#u128 := large
    rw [ite_eq_right lt, decide_eq_false large]

private theorem padding_threshold (padding : U128) (w : Nat)
    (width : w < 2 ^ 64) (hp : padding.val + 1 = 20 * w) :
    (core.num.U128.saturating_add padding 78#u128).val = 20 * w + 77 := by
  have room : 20 * (2 ^ 64 : Nat) + 77 < 2 ^ 128 := by decide
  have sum : padding.val + 78 = 20 * w + 77 := by omega
  have fits : padding.val + 78 < 2 ^ 128 := by omega
  change min (UScalar.max .U128) (padding.val + 78) % (2 ^ 128) = _
  have noSaturation : padding.val + 78 ≤ UScalar.max .U128 := by
    rw [UScalar.max_def]
    change padding.val + 78 ≤ 2 ^ 128 - 1
    omega
  rw [min_eq_right noSaturation, Nat.mod_eq_of_lt fits, sum]

theorem decide_bands (gap bound padding : U128) (w : Nat)
    (width : w < 2 ^ 64)
    (hb : bound.val = 20 * w + 1) (hp : padding.val + 1 = 20 * w) :
    separated_exact_sum_cannot_fit gap bound padding = .ok (decide (20 * w + 77 ≤ gap.val)) := by
  unfold separated_exact_sum_cannot_fit
  by_cases lower : bound.val ≤ gap.val
  · rw [ite_eq_left (show gap ≥ bound from lower)]
    simp only [Std.lift, Std.bind_ok]
    change Result.ok (decide ((core.num.U128.saturating_add padding 78#u128).val ≤ gap.val)) = _
    rw [padding_threshold padding w width hp]
  · rw [ite_eq_right (show ¬ gap ≥ bound from lower)]
    rw [decide_eq_false (show ¬ 20 * w + 77 ≤ gap.val by omega)]

end Feelite.SeparatedSumBand
