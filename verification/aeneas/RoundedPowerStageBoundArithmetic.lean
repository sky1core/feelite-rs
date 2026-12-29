import RoundedPowerDriverSpec

namespace Feelite.RoundedPowerStageBoundProof

open Aeneas Aeneas.Std Result
open Feelite.RoundedPowerDriver (width usize_bound)
open feelite.feelite_decnum.rounded_power (PowerPrecision PowerExponent)

abbrev Range := core.ops.range.Range Usize
abbrev RangeLen := Range → Result Usize
abbrev ILog2 := U32 → Result U32

def ILog2For (ilog2 : ILog2) : Prop :=
  ∀ n : U32, 0 < n.val → ∃ r, ilog2 n = .ok r ∧ 2 ^ r.val ≤ n.val ∧ n.val < 2 ^ (r.val + 1)

def RangeLenFor (len : RangeLen) : Prop :=
  ∀ r : Range, r.start.val ≤ r.end.val →
    ∃ n, len r = .ok n ∧ n.val = r.end.val - r.start.val

structure CoreContractsFor (ilog2 : ILog2) (len : RangeLen) : Prop where
  ilog2 : ILog2For ilog2
  len : RangeLenFor len

noncomputable abbrev extractedLen : RangeLen :=
  feelite.core.iter.traits.exact_size.ExactSizeIterator.len.default
    feelite.core.ops.range.RangeUsize.Insts.CoreIterTraitsExact_sizeExactSizeIteratorUsize

abbrev CoreContracts : Prop := CoreContractsFor feelite.core.num.U32.ilog2 extractedLen

private def logModel (n : U32) : Result U32 :=
  .ok (U32.ofNatCore (Nat.log 2 n.val) (by
    by_cases h : n.val = 0
    · simp [h]
    · have bound := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) h).mpr
            (show n.val < 2 ^ 32 from U32.lt_succ_max n)
      change Nat.log 2 n.val < 4294967296
      omega))

private def lengthModel (r : Range) : Result Usize :=
  .ok (Usize.ofNatCore (r.end.val - r.start.val)
    (usize_bound ((Nat.sub_le ..).trans (by scalar_tac))))

theorem core_contracts_model : CoreContractsFor logModel lengthModel := by
  constructor
  · intro n positive
    refine ⟨_, rfl, ?_, ?_⟩
    · exact Nat.pow_log_le_self 2 (Nat.ne_of_gt positive)
    · exact Nat.lt_pow_succ_log_self (by decide) n.val
  · intro r _
    exact ⟨_, rfl, rfl⟩

private theorem checked {α : Type} {r : Result α} {P : α → Prop} (h : r ⦃ P ⦄) :
    ∃ x, r = .ok x ∧ P x := by
  cases r with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).1 h⟩
  | vis _ _ => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

private theorem usize_lower : U32.max ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h
  · rw [h]
  · rw [h, U32.max_eq, U64.max_eq]; decide

private theorem usize_upper : Usize.max ≤ U64.max := by
  rcases Usize.bounds_eq with h | h
  · rw [h, U32.max_eq, U64.max_eq]; decide
  · rw [h]

private theorem cast_usize (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  exact usize_bound ((show x.val ≤ U32.max from by scalar_tac).trans usize_lower)

private theorem cast_u128 (x : Usize) : (UScalar.cast .U128 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  exact lt_of_le_of_lt ((show x.val ≤ Usize.max from by scalar_tac).trans usize_upper)
    (by simp only [U64.max_eq]; decide)

private theorem min_u128 (x y : U128) : (core.cmp.impls.OrdU128.min x y).val = min x.val y.val := by
  unfold core.cmp.impls.OrdU128.min
  split
  · rename_i h
    exact (Nat.min_eq_right (Nat.le_of_lt (show y.val < x.val from h))).symm
  · rename_i h
    exact (Nat.min_eq_left (Nat.le_of_not_gt (show ¬ y.val < x.val from h))).symm

theorem integer_bound_of_range (coreContract : CoreContracts)
    (operands : feelite.eval.numeric.PowerOperands) (precision : PowerPrecision)
    (r : Range) (updated : Array U8 78#usize)
    (rangeRun : feelite.feelite_decnum.fixed_decimal_coefficient.significant_digit_range
      operands.base.coefficient (Array.repeat 78#usize 0#u8) = .ok (r, updated))
    (ordered : r.start.val ≤ r.end.val) (endFits : r.end.val ≤ 78)
    (powerPositive : 0 < operands.power.val) :
    ∃ operations wide,
      feelite.eval.numeric.PowerOperands.stage_bound operands precision = .ok (operations, wide) ∧
      wide.val = min precision.val ((r.end.val - r.start.val) * operands.power.val) ∧
      (2 ≤ operands.power.val → 4 ≤ operations.val) := by
  obtain ⟨lg, logRun, logLow, logHigh⟩ := coreContract.ilog2 operands.power powerPositive
  obtain ⟨digits, lenRun, digitsVal⟩ := coreContract.len r ordered
  have logVal := (Nat.log_eq_of_pow_le_of_lt_pow logLow logHigh).symm
  have logBound : lg.val < 32 := by
    rw [logVal]
    exact (Nat.log_lt_iff_lt_pow (by decide) (Nat.ne_of_gt powerPositive)).mpr
      (U32.lt_succ_max operands.power)
  let squarings := UScalar.cast .Usize lg
  let reciprocals := core.convert.num.FromUsizeBool.from operands.inverse
  have sqVal : squarings.val = lg.val := cast_usize lg
  have recipVal : reciprocals.val = (if operands.inverse then 1 else 0) := by
    change (core.convert.num.FromUsizeBool.from operands.inverse).val = _
    cases h : operands.inverse <;> simp [core.convert.num.FromUsizeBool.from]
  have recipBound : reciprocals.val ≤ 1 := by rw [recipVal]; split <;> decide
  let digitsWide := UScalar.cast .U128 digits
  let powerWide := core.convert.num.FromU128U32.from operands.power
  have dw : digitsWide.val ≤ 78 := by rw [cast_u128, digitsVal]; omega
  have pw : powerWide.val ≤ 4294967295 := by
    rw [core.convert.num.FromU128U32.from_val_eq]
    exact Nat.le_of_lt_succ (U32.lt_succ_max operands.power)
  have productFits : digitsWide.val * powerWide.val ≤ U128.max := by
    exact (Nat.mul_le_mul dw pw).trans (by rw [U128.max_eq]; decide)
  obtain ⟨prod, productRun, productVal⟩ := checked (U128.mul_spec productFits)
  have max : 4294967295 ≤ Usize.max := by simpa only [U32.max_eq] using usize_lower
  obtain ⟨twice, twiceRun, twiceVal⟩ := checked
    (Usize.add_spec (x := squarings) (y := squarings) (by omega))
  obtain ⟨sum, sumRun, sumVal⟩ := checked
    (Usize.add_spec (x := twice) (y := reciprocals) (by omega))
  obtain ⟨ops, opsRun, opsVal⟩ := checked
    (Usize.mul_spec (x := 2#usize) (y := sum) (by change 2 * sum.val ≤ Usize.max; omega))
  let wide := core.cmp.impls.OrdU128.min (UScalar.cast .U128 precision) prod
  refine ⟨ops, wide, ?_, ?_, ?_⟩
  · unfold feelite.eval.numeric.PowerOperands.stage_bound
      feelite.feelite_decnum.rounded_power.integer_power_stage_bound
    simp only [PowerExponent.get, PowerPrecision.get, feelite.feelite_decnum.positive_decimal.PositiveDecimal.get,
      Std.bind_ok, Std.lift]
    rw [logRun, Std.bind_ok, rangeRun, Std.bind_ok]
    change (do
      let n ← extractedLen r
      let p ← UScalar.cast .U128 n * powerWide
      let t ← squarings + squarings
      let v ← t + reciprocals
      let u ← 2#usize * v
      ok (u, core.cmp.impls.OrdU128.min (UScalar.cast .U128 precision) p)) = ok (ops, wide)
    rw [lenRun, Std.bind_ok]
    rw [productRun, Std.bind_ok, twiceRun, Std.bind_ok, sumRun, Std.bind_ok, opsRun, Std.bind_ok]
  · change (core.cmp.impls.OrdU128.min (UScalar.cast .U128 precision) prod).val = _
    rw [min_u128, cast_u128, productVal]
    change min precision.val ((UScalar.cast .U128 digits).val *
      (core.convert.num.FromU128U32.from operands.power).val) = _
    rw [cast_u128, core.convert.num.FromU128U32.from_val_eq, digitsVal]
  · intro powerTwo
    have lgPos : 0 < lg.val := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h] at logHigh
      omega
    rw [opsVal, sumVal, twiceVal, sqVal]
    change 4 ≤ 2 * (lg.val + lg.val + reciprocals.val)
    omega

#print axioms core_contracts_model
#print axioms integer_bound_of_range

end Feelite.RoundedPowerStageBoundProof
