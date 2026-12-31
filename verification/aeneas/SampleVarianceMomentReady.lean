import SampleVarianceMomentSpec
import ScaledRadicandProof
import DivisionNormalize

namespace Feelite.SampleVarianceMoment

open Aeneas.Std
open SampleVarianceMomentSpec
open DivisionCorePremises (wordsValue)

theorem ready_with_division : ReadyWithDivisionStatement := by
  intro contracts v a e d positive decimal s scale h k words
  dsimp only
  let shift := e + 2 * (scale : Int)
  let i := shift.toNat
  let j := (-shift).toNat
  intro drop grow room
  obtain ⟨input, t, r, tail, sticky, prepared, steps⟩ :=
    ScaledRadicand.preparation_with_division contracts s d i j k h positive drop grow room
  refine ⟨input, t, r, tail, sticky, prepared, steps, ?_⟩
  let numerator := SquareRootMidpointSpec.num (wordsValue input.val) (core.convert.num.FromU128U64.from d)
    (core.convert.num.FromU128U64.from t) k.val tail
  let denominator := SquareRootMidpointSpec.den (core.convert.num.FromU128U64.from d) k.val
  have gap : (i : Int) - (j : Int) = e + 2 * (scale : Int) := by
    dsimp [i, j, shift]
    omega
  have exponent : (i : Int) = e + ((2 * scale : Nat) : Int) + (j : Int) := by
    push_cast
    omega
  have powers : (10 : ℚ) ^ i = (10 : ℚ) ^ e * 10 ^ (2 * scale) * 10 ^ j := by
    have ten : (10 : ℚ) ≠ 0 := by decide
    rw [← zpow_natCast (10 : ℚ) i, exponent, zpow_add₀ ten, zpow_add₀ ten,
      zpow_natCast, zpow_natCast]
  have normalized : (a : ℚ) * (10 : ℚ) ^ e = v * (d.val : ℚ) := by
    simpa only [DivisionProof.decimalValue_eq, Int.cast_natCast] using decimal
  have base : 0 < (d.val : ℚ) * 10 ^ j :=
    mul_pos (Nat.cast_pos.mpr positive) (pow_pos (by decide) _)
  change (numerator : ℚ) = v * 10 ^ (2 * scale) * (denominator : ℚ)
  apply mul_right_cancel₀ (ne_of_gt base)
  calc
    (numerator : ℚ) * ((d.val : ℚ) * 10 ^ j) =
        (a : ℚ) * 10 ^ i * (denominator : ℚ) := by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, words, core.convert.num.FromU128U64.from_val_eq] using
        congrArg (fun n : Nat => (n : ℚ)) prepared.scale.value
    _ = ((a : ℚ) * (10 : ℚ) ^ e) * 10 ^ (2 * scale) * 10 ^ j *
        (denominator : ℚ) := by
      rw [powers]
      ac_rfl
    _ = _ := by
      rw [normalized]
      ac_rfl

theorem ready : ReadyStatement := by
  intro contracts v a e d positive decimal s scale h k words
  dsimp only
  intro drop grow room
  obtain ⟨input, t, r, tail, sticky, prepared, _, value⟩ :=
    ready_with_division contracts v a e d positive decimal s scale h k words drop grow room
  exact ⟨input, t, r, tail, sticky, prepared, value⟩

end Feelite.SampleVarianceMoment
