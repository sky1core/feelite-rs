import SumSpanRejectionSpec
import SignedSumAccumulatorPremises

namespace Feelite.SumSpanRejection

open Aeneas Aeneas.Std
open SumSpanRejectionSpec
open feelite_decnum

open private natAbs_signed from SignedSumAccumulatorPremises

private theorem radix_power_lt (w : Nat) (positive : 0 < w) :
    (2 : Nat) ^ (64 * w) < 10 ^ (20 * w) := by
  simpa only [pow_mul] using
    Nat.pow_lt_pow_left (a := 2 ^ 64) (b := 10 ^ 20) (by decide) (Nat.ne_of_gt positive)

private theorem lower_bounds (a : wide.Wide) (positive : 0 < a.words.val.length)
    (nonzero : Coefficient a ≠ 0) :
    Low (Coefficient a) (20 * a.words.val.length + 1) (20 * a.words.val.length - 1) := by
  let w := a.words.val.length
  have magnitude : (Coefficient a).natAbs < 10 ^ (20 * w) := by
    rw [Coefficient, natAbs_signed]
    have bound := DivisionCorePremises.wordsValue_lt a.words.val
    rw [DivisionCorePremises.radix, ← pow_mul] at bound
    exact lt_trans bound (radix_power_lt w positive)
  have padding : 20 * w - 1 + 1 = 20 * w := by
    change 0 < w at positive
    omega
  change 2 * (Coefficient a).natAbs < 10 ^ (20 * w + 1) ∧
    ¬ (10 : Int) ^ (20 * w - 1 + 1) ∣ Coefficient a
  constructor
  · rw [pow_succ]
    omega
  · rw [padding]
    intro divides
    have dividesAbs : (10 : Nat) ^ (20 * w) ∣ (Coefficient a).natAbs := by
      simpa only [Int.natAbs_pow, show (10 : Int).natAbs = 10 from rfl] using
        Int.natAbs_dvd_natAbs.mpr divides
    exact (not_le_of_gt magnitude) (Nat.le_of_dvd (Int.natAbs_pos.mpr nonzero) dividesAbs)

theorem lower : LowerStatement := by
  intro a nonempty live
  have read : wide.Wide.coefficient_words a = .ok a.words.slice := by
    have deref : alloc.vec.Vec.deref a.words = a.words.slice := Slice.val_from _ _
    simp only [wide.Wide.coefficient_words, deref]
  have positive : 0 < a.words.val.length := List.length_pos_iff.mpr nonempty
  have width : a.words.val.length < 2 ^ 64 := by
    have size := a.words.property
    rcases Usize.bounds_eq with h | h
    · rw [h, U32.max_eq] at size
      omega
    · rw [h, U64.max_eq] at size
      omega
  have nonzero : Coefficient a ≠ 0 := by
    intro zero
    apply live
    change DivisionSpec.decimalValue (Coefficient a) a.exponent.val = 0
    simp [DivisionSpec.decimalValue, zero]
  let w := a.words.val.length
  change 0 < w at positive
  change w < 2 ^ 64 at width
  have digitsFit : 20 * w + 1 < 2 ^ 128 := by omega
  have room : 20 * w - 1 + 78 < 2 ^ 128 := by omega
  have paddingFits : 20 * w - 1 < 2 ^ 128 := by omega
  let m := U128.ofNatCore (20 * w + 1) digitsFit
  let p := U128.ofNatCore (20 * w - 1) paddingFits
  have digits : m.val = 20 * w + 1 := U128.ofNatCore_val_eq digitsFit
  have padding : p.val = 20 * w - 1 := U128.ofNatCore_val_eq paddingFits
  refine ⟨m, p, read, ⟨positive, width⟩, digits, ?_, ?_, ?_⟩
  · rw [padding]
    change 20 * w - 1 + 1 = 20 * w
    omega
  · simpa only [padding] using room
  · rw [digits, padding]
    exact lower_bounds a positive nonzero

end Feelite.SumSpanRejection
