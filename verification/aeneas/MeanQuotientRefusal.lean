import MeanQuotientSpec
import AggregateDecimalDownshiftRound
import DivisionDecimal

namespace Feelite.MeanQuotient

open MeanQuotientSpec
open DivisionCorePremises (capacity)
open DivisionProof (coefficient_at_finer_exponent)
open AggregateDecimalDownshiftSpec (Nearest signed)

private theorem signed_natAbs (y : Nat) (negative : Bool) : (signed y negative).natAbs = y := by
  cases negative <;> simp [signed]

theorem refusal : RefusalStatement := by
  intro n d e t positive ordered tooLarge
  have targetGap : (t - e).toNat = 0 := Int.toNat_eq_zero.mpr (sub_nonpos.mpr ordered)
  have best (y : Nat) : Best n d e t y ↔ Nearest (n * 10 ^ (e - t).toNat) d y := by
    simp only [Best, targetGap, pow_zero, Nat.mul_one]
  constructor
  · let num := n * 10 ^ (e - t).toNat
    have nearest := AggregateDecimalDownshift.nearest (num / d) (num % d) d (Nat.mod_lt num positive)
    exact ⟨_, (best _).2 (by simpa only [Nat.div_add_mod'] using nearest)⟩
  · intro y hy negative
    rintro ⟨c, f, width, _, equal⟩
    have oversized := tooLarge y ((best y).1 hy)
    have tenMagnitude : (10 : Int).natAbs = 10 := by decide
    change c.natAbs < capacity at width
    rcases le_total t f with coarser | finer
    · have factors : y = c.natAbs * 10 ^ (f - t).toNat := by
        simpa only [Int.natAbs_mul, Int.natAbs_pow, signed_natAbs, tenMagnitude] using
          congrArg Int.natAbs (coefficient_at_finer_exponent coarser equal.symm)
      exact (not_le_of_gt width) (oversized c.natAbs _ factors)
    · have factors : c.natAbs = y * 10 ^ (t - f).toNat := by
        simpa only [Int.natAbs_mul, Int.natAbs_pow, signed_natAbs, tenMagnitude] using
          congrArg Int.natAbs (coefficient_at_finer_exponent finer equal)
      have y_le_coefficient : y ≤ c.natAbs := by
        rw [factors]
        exact Nat.le_mul_of_pos_right y (pow_pos (by decide) _)
      exact (not_le_of_gt width) ((oversized y 0 (by simp)).trans y_le_coefficient)

end Feelite.MeanQuotient
