import SampleVarianceMomentSpec
import SumDecimalAlignmentProof

namespace Feelite.SampleVarianceMoment

open Aeneas Aeneas.Std
open SampleVarianceMomentSpec
open SumDecimalAlignmentSpec (count)
open DivisionCorePremises (radix wordsValue)
open DivisionSpec (FixedExactDecimal coefficientValue exactValue)

private theorem aligned_natAbs (b : I64) (x : FixedExactDecimal) :
    (aligned b x).natAbs = coefficientValue x.coefficient * 10 ^ shift b x := by
  unfold aligned
  split <;> simp [Int.natAbs_mul, Int.natAbs_pow]

private theorem scale_le_radix_power (d : Nat) : (10 : Nat) ^ d ≤ radix ^ count d := by
  have places : d ≤ 19 * count d := by unfold count; omega
  have block_lt : (10 : Nat) ^ 19 < radix := by decide
  calc
    (10 : Nat) ^ d ≤ 10 ^ (19 * count d) := Nat.pow_le_pow_right (by decide) places
    _ = (10 ^ 19) ^ count d := by rw [pow_mul]
    _ ≤ radix ^ count d := Nat.pow_le_pow_left block_lt.le _

theorem row : RowStatement := by
  intro contracts b x w basis_le measure
  obtain ⟨used, _, steps, _, trimmed, used_pos, _, _, count_eq, width_eq⟩ := measure.width
  have width : w = used.val + count (shift b x) := width_eq.trans (congrArg (used.val + ·) count_eq)
  refine ⟨measure, ?_, ?_, ?_, ?_⟩
  · unfold slot
    omega
  · have coefficient_lt : coefficientValue x.coefficient < radix ^ used.val := by
      have h := DivisionCorePremises.wordsValue_lt (x.coefficient.val.take used.val)
      rw [trimmed.value, List.length_take, Nat.min_eq_left trimmed.1] at h
      rwa [DivisionProof.coefficient_words]
    rw [aligned_natAbs, width, pow_add]
    calc
      coefficientValue x.coefficient * 10 ^ shift b x < radix ^ used.val * 10 ^ shift b x :=
        Nat.mul_lt_mul_of_pos_right coefficient_lt (Nat.pow_pos (by decide))
      _ ≤ radix ^ used.val * radix ^ count (shift b x) :=
        Nat.mul_le_mul_left _ (scale_le_radix_power _)
  · have exponent_eq : b.val + (shift b x : Int) = x.exponent.val := by
      unfold shift
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr basis_le)]
      omega
    unfold aligned exactValue
    exact SumDecimalAlignment.exact_value _ _ _ _ exponent_eq
  · intro d scratch shift_eq room
    have input_room : x.coefficient.to_slice.val.length + count d.val ≤ scratch.val.length := by
      rwa [DivisionProof.uint256_slice_length]
    obtain ⟨u, out, run_eq, length_eq, clean⟩ :=
      SumDecimalAlignment.statement contracts x.coefficient.to_slice d scratch input_room
    have input_value : wordsValue x.coefficient.to_slice.val = coefficientValue x.coefficient := by
      rw [DivisionProof.slice_array_val, DivisionProof.coefficient_words]
    rw [input_value, shift_eq, ← aligned_natAbs] at clean
    refine ⟨u, out, run_eq, length_eq, clean, ?_⟩
    rw [clean.2.1, aligned_natAbs, Nat.cast_mul, Nat.cast_pow]
    unfold aligned
    cases x.negative <;> simp [neg_mul]

end Feelite.SampleVarianceMoment
