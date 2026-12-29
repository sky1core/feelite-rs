import Aeneas

namespace Feelite.ScalarRewrites

open Aeneas Aeneas.Std

theorem wrapping_sub_cast_val (a b : I64) (h : b.val ≤ a.val) :
    (core.num.U64.wrapping_sub (IScalar.hcast .U64 a) (IScalar.hcast .U64 b)).val =
      (a.val - b.val).toNat := by
  rw [core.num.U64.wrapping_sub_val_eq, IScalar.hcast_val_eq, IScalar.hcast_val_eq, UScalar.size_def]
  change ((a.val % 18446744073709551616).toNat +
      (18446744073709551616 - (b.val % 18446744073709551616).toNat)) %
      18446744073709551616 = _
  have ha := a.hBounds
  have hb := b.hBounds
  change -9223372036854775808 ≤ a.val ∧ a.val < 9223372036854775808 at ha
  change -9223372036854775808 ≤ b.val ∧ b.val < 9223372036854775808 at hb
  omega

theorem negative_cast_magnitude (x : I64) (h : x < 0#i64) :
    (core.num.U64.wrapping_sub 0#u64 (IScalar.hcast .U64 x)).val = x.val.natAbs := by
  change x.val < 0 at h
  have hv := wrapping_sub_cast_val 0#i64 x (by change x.val ≤ 0; omega)
  change (core.num.U64.wrapping_sub 0#u64 (IScalar.hcast .U64 x)).val =
    (0 - x.val).toNat at hv
  rw [hv]
  omega

theorem bits_sub_leading_zeros (x : U64) :
    (core.num.U64.BITS - core.num.U64.leading_zeros x) ⦃ width =>
      width.val = if x.val = 0 then 0 else x.val.log2 + 1 ⦄ := by
  have hzeros : (core.num.U64.leading_zeros x).val =
      if x.val = 0 then 64 else 64 - x.val.log2 - 1 := by
    have hzero : x.bv = 0 ↔ x.val = 0 := BitVec.toNat_inj.symm
    change (BitVec.ofNat 32 (BitVec.leadingZeros x.bv)).toNat = _
    rw [BitVec.toNat_ofNat]
    unfold BitVec.leadingZeros
    change (if x.bv = 0 then 64 else 64 - Nat.log 2 x.val - 1) % 2^32 = _
    rw [← Nat.log2_eq_log_two]
    by_cases hz : x.val = 0
    · rw [ite_eq_left hz, ite_eq_left (hzero.mpr hz)]
    · rw [ite_eq_right hz, ite_eq_right (mt hzero.mp hz)]
      omega
  have hbound : (core.num.U64.leading_zeros x).val ≤ core.num.U64.BITS.val := by
    change _ ≤ 64
    rw [hzeros]
    split <;> omega
  apply WP.spec_mono (U32.sub_spec hbound)
  rintro width ⟨hv, _⟩
  change width.val = 64 - (core.num.U64.leading_zeros x).val at hv
  rw [hv, hzeros]
  by_cases h : x.val = 0
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right h]
    have hx : x.val < 2 ^ 64 := U64.lt_succ_max x
    have hlog := (Nat.log2_lt h).mpr hx
    omega

open Aeneas.Std.Result

private theorem widened_value (x : I64) : (IScalar.cast .I128 x).val = x.val := by
  have h := IScalar.cast_inBounds_spec .I128 x (by scalar_tac)
  simpa only [lift, WP.spec_ok] using h

theorem magnitude_value (x : I64) :
    let wide := IScalar.cast .I128 x
    ∃ m : I128, (if wide < 0#i128 then IScalar.neg wide else .ok wide) = .ok m ∧
      m.val = (x.val.natAbs : Int) := by
  dsimp only
  let wide := IScalar.cast .I128 x
  have hw : wide.val = x.val := widened_value x
  by_cases h : wide < 0#i128
  · have hx : x.val < 0 := by
      simpa only [IScalar.lt_equiv, hw, show (0#i128).val = 0 from rfl] using h
    have hmin : wide ≠ IScalar.min .I128 := by
      intro he
      have hlo := (IScalar.hBounds x).1
      rw [hw, IScalar.min_IScalarTy_I128_eq, I128.min_eq] at he
      simp only [IScalarTy.I64_numBits_eq] at hlo
      omega
    have hneg := IScalar.neg_step wide hmin
    rw [ite_eq_left h]
    cases hr : IScalar.neg wide with
    | ret m =>
      have hm : m.val = -wide.val := (WP.spec_ok m).1 (hr ▸ hneg)
      exact ⟨m, rfl, by rw [hm, hw, Int.ofNat_natAbs_of_nonpos hx.le]⟩
    | vis _ _ => simp only [hr, WP.spec_vis] at hneg
    | div => simp only [hr, WP.spec_div] at hneg
  · have hx : 0 ≤ x.val := by
      simpa only [IScalar.lt_equiv, hw, show (0#i128).val = 0 from rfl, not_lt] using h
    exact ⟨wide, ite_eq_right h, hw.trans (Int.ofNat_natAbs_of_nonneg hx).symm⟩

theorem word_value (x : I64) (m : I128) (hm : m.val = (x.val.natAbs : Int)) :
    (IScalar.hcast .U64 m).val = x.val.natAbs := by
  have hlo := (IScalar.hBounds x).1
  have hhi := (IScalar.hBounds x).2
  simp only [IScalarTy.I64_numBits_eq] at hlo hhi
  have h := IScalar.hcast_inBounds_spec .U64 m (by
    rw [hm, UScalar.max_UScalarTy_U64_eq, U64.max_eq]
    omega)
  simp only [lift, WP.spec_ok, hm] at h
  omega

end Feelite.ScalarRewrites
