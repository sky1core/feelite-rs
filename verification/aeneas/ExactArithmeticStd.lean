import ExactDecimalArithmeticPremises

namespace Feelite.ExactArithmeticStd
open Aeneas Aeneas.Std
open ExactDecimalArithmeticPremises

section ExtractedStandardBodies

theorem fromU32 :
    FromU32Premise feelite_decnum.I128.Insts.CoreConvertFromU32.from := by
  intro x
  refine ⟨UScalar.hcast .I128 x, rfl, ?_⟩
  rw [UScalar.hcast_val_eq]
  have h := U32.lt_succ_max x
  change Int.bmod (x.val : Int) (2^128) = _
  apply Int.bmod_eq_of_le_mul_two <;> omega

theorem unsignedAbs :
    UnsignedAbsPremise feelite_decnum.core.num.I128.unsigned_abs := by
  intro a
  have range := a.hBounds
  change -(2 ^ 127 : Int) ≤ a.val ∧ a.val < 2 ^ 127 at range
  unfold feelite_decnum.core.num.I128.unsigned_abs
  by_cases h : a < 0#i128
  · have neg : a.val < 0 := by scalar_tac
    simp only [h, ite_true, Std.bind_ok]
    refine ⟨_, rfl, ?_⟩
    rw [IScalar.hcast_val_eq, I128.wrapping_sub_val_eq]
    have zero : (0#i128).val = 0 := by decide
    rw [zero, zero_sub]
    change ((-a.val).bmod (2^128) % ((2^128 : Nat) : Int)).toNat = _
    rw [Int.bmod_emod, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · have pos : 0 ≤ a.val := by scalar_tac
    simp only [h, ite_false, Std.bind_ok]
    refine ⟨_, rfl, ?_⟩
    rw [IScalar.hcast_val_eq]
    change (a.val % (2^128)).toNat = _
    rw [Int.emod_eq_of_lt pos (by omega)]
    omega

theorem signedCastInRange (w : I128) (lo : -(2^63 : Int) ≤ w.val) (hi : w.val < 2^63) :
    (IScalar.cast .I64 w).val = w.val := by
  rw [IScalar.cast_val_eq]
  change Int.bmod w.val (2^64) = w.val
  apply Int.bmod_eq_of_le_mul_two <;> omega

theorem unsignedCastInRange (w : I128) (lo : 0 ≤ w.val) (hi : w.val < 2^64) :
    ((IScalar.hcast .U64 w).val : Int) = w.val := by
  rw [IScalar.hcast_val_eq]
  change Int.ofNat ((w.val % (2^64)).toNat) = w.val
  rw [Int.emod_eq_of_lt lo hi]
  exact Int.toNat_of_nonneg lo

theorem toI64 (w : I128) :
    ((-(2^63 : Int) ≤ w.val ∧ w.val < 2^63) →
      ∃ v, feelite_decnum.I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from w =
        .ok (.Ok v) ∧ v.val = w.val) ∧
    (¬ (-(2^63 : Int) ≤ w.val ∧ w.val < 2^63) →
      feelite_decnum.I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from w = .ok (.Err ())) := by
  have min : ((-9223372036854775808)#i128).val = -(2^63 : Int) := by decide
  have max : (9223372036854775807#i128).val = (2^63 : Int) - 1 := by decide
  unfold feelite_decnum.I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from
  by_cases a : w < (-9223372036854775808)#i128
  · have h : w.val < -(2^63 : Int) := by rw [← min]; scalar_tac
    exact ⟨fun hfit => False.elim (by omega), fun _ => by simp only [a, ite_true]⟩
  · have lo : -(2^63 : Int) ≤ w.val := by rw [← min]; scalar_tac
    by_cases b : w > 9223372036854775807#i128
    · have h : (2^63 : Int) - 1 < w.val := by rw [← max]; scalar_tac
      exact ⟨fun hfit => False.elim (by omega), fun _ => by simp only [a, b, ite_true, ite_false]⟩
    · have h : w.val ≤ (2^63 : Int) - 1 := by rw [← max]; scalar_tac
      have hi : w.val < 2^63 := by omega
      exact ⟨fun _ => ⟨_, by simp only [a, b, ite_false, Std.lift, Std.bind_ok], signedCastInRange w lo hi⟩,
        fun hn => False.elim (hn ⟨lo, hi⟩)⟩

theorem toU64 (w : I128) :
    ((0 ≤ w.val ∧ w.val < 2^64) →
      ∃ v, feelite_decnum.U64.Insts.CoreConvertTryFromI128TryFromIntError.try_from w =
        .ok (.Ok v) ∧ (v.val : Int) = w.val) ∧
    (¬ (0 ≤ w.val ∧ w.val < 2^64) →
      feelite_decnum.U64.Insts.CoreConvertTryFromI128TryFromIntError.try_from w = .ok (.Err ())) := by
  have max : (18446744073709551615#i128).val = (2^64 : Int) - 1 := by decide
  unfold feelite_decnum.U64.Insts.CoreConvertTryFromI128TryFromIntError.try_from
  by_cases a : w < 0#i128
  · have h : w.val < 0 := by scalar_tac
    exact ⟨fun hfit => False.elim (by omega), fun _ => by simp only [a, ite_true]⟩
  · have lo : 0 ≤ w.val := by scalar_tac
    by_cases b : w > 18446744073709551615#i128
    · have h : (2^64 : Int) - 1 < w.val := by rw [← max]; scalar_tac
      exact ⟨fun hfit => False.elim (by omega), fun _ => by simp only [a, b, ite_true, ite_false]⟩
    · have h : w.val ≤ (2^64 : Int) - 1 := by rw [← max]; scalar_tac
      have hi : w.val < 2^64 := by omega
      exact ⟨fun _ => ⟨_, by simp only [a, b, ite_false, Std.lift, Std.bind_ok], unsignedCastInRange w lo hi⟩,
        fun hn => False.elim (hn ⟨lo, hi⟩)⟩

#print axioms fromU32
#print axioms unsignedAbs
#print axioms toI64
#print axioms toU64

end ExtractedStandardBodies
end Feelite.ExactArithmeticStd
