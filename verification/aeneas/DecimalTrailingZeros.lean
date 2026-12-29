import PublicClassificationPremises
import DecimalPadding

namespace Feelite.DecimalTrailingZeros

open Aeneas Aeneas.Std
open PublicClassificationPremises (decimalValuation pow_dvd_iff_le_valuation trailingZerosCount)
open PublicClassificationSpec (coefficientValue)
open feelite.feelite_decnum.decimal_factors

private theorem valuation_of_reduced {n reduced count limit : Nat} (nonzero : n ≠ 0)
    (countBound : count ≤ limit) (value : n = reduced * 10 ^ count)
    (last : count < limit → reduced % 10 ≠ 0) :
    count = min (decimalValuation n) limit := by
  have valuationBound := (pow_dvd_iff_le_valuation nonzero count).mp
    ⟨reduced, value.trans (Nat.mul_comm _ _)⟩
  apply Nat.le_antisymm (le_min valuationBound countBound)
  by_contra! tooSmall
  have belowLimit : count < limit := lt_of_lt_of_le tooSmall (min_le_right _ _)
  have nextBound : count + 1 ≤ decimalValuation n :=
    lt_of_lt_of_le tooSmall (min_le_left _ _)
  obtain ⟨q, divided⟩ := (pow_dvd_iff_le_valuation nonzero (count + 1)).mpr nextBound
  rw [pow_succ, mul_assoc, value, Nat.mul_comm reduced] at divided
  have quotient : reduced = 10 * q := Nat.eq_of_mul_eq_mul_left (by positivity) divided
  exact last belowLimit (Nat.dvd_iff_mod_eq_zero.mp ⟨q, quotient⟩)

def PaddingPremise : Prop := DecimalPadding.RemovesZeros coefficientValue Uint256.remove_decimal_padding

def Statement : Prop := PublicClassificationPremises.TrailingZerosPremise Uint256.trailing_decimal_zeros

theorem of_padding (padding : PaddingPremise) : Statement := by
  intro a limit
  obtain ⟨reduced, count, run, bound, _, value, noneRemoved, last⟩ := padding a limit
  refine ⟨count, ?_, ?_⟩
  · unfold Uint256.trailing_decimal_zeros
    rw [run, Std.bind_ok]
    rfl
  · by_cases zero : coefficientValue a = 0
    · simpa only [trailingZerosCount, ite_eq_left zero] using noneRemoved zero
    · simpa only [trailingZerosCount, ite_eq_right zero] using valuation_of_reduced zero bound value (last zero)

end Feelite.DecimalTrailingZeros

#print axioms Feelite.DecimalTrailingZeros.of_padding
