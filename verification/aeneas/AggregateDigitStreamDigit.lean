import AggregateDigitStreamSpec
import DivisionWordProofs

namespace Feelite.AggregateDigitStream

open Aeneas Aeneas.Std
open AggregateDigitStreamSpec
open DivisionCorePremises (radix)
open DivisionProof (checked)
open feelite_decnum

theorem digit_correct : DigitStatement := by
  intro r d hr hd
  let wide := core.convert.num.FromU128U64.from r
  have wideValue : wide.val = r.val := core.convert.num.FromU128U64.from_val_eq r
  have mulFits : wide.val * (10#u128).val ≤ U128.max := by
    rw [wideValue, show (10#u128).val = 10 from rfl, U128.max_eq]
    apply Nat.le_of_lt
    change r.val * 10 < 2 ^ 128 - 1
    calc
      r.val * 10 < radix * 10 := Nat.mul_lt_mul_of_pos_right (U64.lt_succ_max r) (by decide)
      _ ≤ 2 ^ 128 - 1 := by decide
  obtain ⟨scaled, mulOk, mulValue⟩ := checked (U128.mul_spec mulFits)
  have scaledValue : scaled.val = 10 * r.val := by
    change scaled.val = wide.val * (10#u128).val at mulValue
    rw [mulValue, wideValue, show (10#u128).val = 10 from rfl, Nat.mul_comm]
  have dPos : 0 < d.val := Nat.zero_lt_of_lt hr
  obtain ⟨quotient, divOk, quotientValue⟩ := UScalar.div_spec scaled (Nat.ne_of_gt dPos)
  obtain ⟨remainder, remOk, remainderValue⟩ :=
    checked (U128.rem_spec scaled (Nat.ne_of_gt dPos))
  have quotientDigit : quotient.val < 10 := by
    rw [quotientValue, scaledValue]
    exact (Nat.div_lt_iff_lt_mul dPos).2 (Nat.mul_lt_mul_of_pos_left hr (by decide))
  have remainderBound : remainder.val < d.val := by
    rw [remainderValue]
    exact Nat.mod_lt _ dPos
  have quotientCast := UScalar.cast_val_mod_pow_of_inBounds_eq .U64 quotient
    (quotientDigit.trans (show 10 < radix by decide))
  have remainderCast := UScalar.cast_val_mod_pow_of_inBounds_eq .U64 remainder
    (remainderBound.trans hd)
  refine ⟨UScalar.cast .U64 quotient, UScalar.cast .U64 remainder, ?_, ?_⟩
  · unfold fixed_division.mean_quotient.decimal_digit_words
    change core.convert.num.FromU128U64.from r * 10#u128 = Result.ok scaled at mulOk
    simp only [Std.lift, Std.bind_ok, mulOk, divOk, remOk]
  · rw [quotientCast, remainderCast]
    refine ⟨quotientDigit, remainderBound, ?_⟩
    rw [quotientValue, remainderValue, ← scaledValue]
    exact (Nat.div_add_mod _ _).symm

end Feelite.AggregateDigitStream
