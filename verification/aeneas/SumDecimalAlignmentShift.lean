import SumDecimalAlignmentSpec

namespace Feelite.SumDecimalAlignment

open Aeneas Aeneas.Std
open SumDecimalAlignmentSpec
open feelite_decnum

theorem steps : Steps := by
  intro d
  obtain ⟨k, hk, hval⟩ := DivisionProof.checked
    (Aeneas.Std.core.num.U128.div_ceil.spec d 19#u128 (by decide))
  change k.val = d.val ⌈/⌉ (19 : Nat) at hval
  refine ⟨k, hk, ?_, ?_⟩
  · rw [hval, Nat.ceilDiv_eq_add_pred_div, count]
    rw [Nat.add_sub_assoc (by decide : 1 ≤ 19)]
  · intro n
    rw [hval, Nat.mul_comm n 19]
    exact ceilDiv_le_iff_le_mul (by decide : 0 < (19 : Nat))

private theorem i64_bounds (x : I64) :
    -9223372036854775808 ≤ x.val ∧ x.val ≤ 9223372036854775807 := by
  have h : -9223372036854775808 ≤ x.val ∧ x.val < 9223372036854775808 := x.hBounds
  omega

private theorem widen_value (x : I64) : (IScalar.cast .I128 x).val = x.val := by
  have h := i64_bounds x
  have hw := IScalar.cast_inBounds_spec .I128 x (by
    rw [IScalar.min_IScalarTy_I128_eq, IScalar.max_IScalarTy_I128_eq, I128.min_eq, I128.max_eq]
    omega)
  simpa only [Std.lift, WP.spec_ok] using hw

private theorem gap_returns (e base : I64) :
    ∃ gap, wide.mean.exponent_gap e base = .ok gap ∧ gap.val = e.val - base.val := by
  have he := i64_bounds e
  have hb := i64_bounds base
  have hmin : I128.min ≤ e.val - base.val := by rw [I128.min_eq]; omega
  have hmax : e.val - base.val ≤ I128.max := by rw [I128.max_eq]; omega
  obtain ⟨gap, hgap, hval⟩ := DivisionProof.checked (I128.sub_spec
    (x := IScalar.cast .I128 e) (y := IScalar.cast .I128 base)
    (by simpa only [widen_value] using hmin)
    (by simpa only [widen_value] using hmax))
  refine ⟨gap, ?_, ?_⟩
  · simpa only [wide.mean.exponent_gap, Std.lift, Std.bind_ok] using hgap
  · simpa only [widen_value] using hval

theorem shift : Shift := by
  intro a b h
  let base := if a.words.val = [] then b.exponent else a.exponent
  have hbase : base.val ≤ b.exponent.val := by
    by_cases hempty : a.words.val = []
    · simp [base, hempty]
    · simpa only [base, ite_eq_right hempty] using h.resolve_left hempty
  obtain ⟨gap, hgap, hval⟩ := gap_returns b.exponent base
  have ha := i64_bounds base
  have hb := i64_bounds b.exponent
  have hcast := IScalar.hcast_inBounds_spec .U64 gap (by
    rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq, hval]
    omega)
  have hshift : ((IScalar.hcast .U64 gap).val : Int) = gap.val := by
    simpa only [Std.lift, WP.spec_ok] using hcast
  refine ⟨⟨base, IScalar.hcast .U64 gap⟩, ?_, rfl, ?_⟩
  · unfold wide.mean.right_alignment
    have hselect :
        (if decide (a.words.length = 0) then Result.ok b.exponent else Result.ok a.exponent) =
          Result.ok base := by
      by_cases hempty : a.words.val = [] <;> simp [Slice.length, base, hempty]
    simp only [Aeneas.Std.core.slice.Slice.is_empty, Std.bind_ok, hselect, hgap, Std.lift]
  · change base.val + ((IScalar.hcast .U64 gap).val : Int) = b.exponent.val
    rw [hshift, hval]
    omega

private theorem decimal_value_eq (x e : Int) :
    DivisionSpec.decimalValue x e = (x : ℚ) * (10 : ℚ) ^ e := by
  by_cases h : x = 0 <;> simp [DivisionSpec.decimalValue, h]

theorem exact_value : Exact := by
  intro x base e d h
  simp only [decimal_value_eq, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [← h, add_comm base, zpow_add₀ (by decide : (10 : ℚ) ≠ 0), zpow_natCast, mul_assoc]

end Feelite.SumDecimalAlignment
