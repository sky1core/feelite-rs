import ExactDecimalArithmeticSmallGap
import SeparatedSumBandDecision

namespace Feelite.ExactDecimalArithmeticProof

open Aeneas Aeneas.Std Result
open ExactDecimalArithmeticSpec ExactDecimalArithmeticPremises
open feelite_decnum
open fixed_exact.normalized

private theorem remove_padding (c : Contracts) (a : Uint256) (e : I128) (neg : Bool)
    (nonzero : coefficientValue a ≠ 0)
    (low : -(2 ^ 63 : Int) ≤ e.val) (high : e.val < 2 ^ 63) :
    ∃ x y, exponent_without_padding a e = .ok (x, y) ∧
      -(2 ^ 64 : Int) ≤ y.val ∧ y.val ≤ 2 ^ 64 ∧
      value x y.val neg = value a e.val neg ∧ signed (coefficientValue x) neg ≠ 0 ∧
      ¬ (10 : Int) ∣ signed (coefficientValue x) neg := by
  obtain ⟨x, count, hr, _, small, he, _, ht⟩ := c.padding a core.num.U64.MAX
  have hx : coefficientValue x ≠ 0 := by
    intro zero
    exact nonzero (by simp [he, zero])
  obtain ⟨inc, hi, hv⟩ := c.fromU32Holds count
  have bound : I128.min ≤ e.val + inc.val ∧ e.val + inc.val ≤ I128.max := by
    rw [hv]
    scalar_tac
  obtain ⟨y, hy, hsum⟩ := checked (I128.add_spec (x := e) (y := inc) bound.1 bound.2)
  have hval : y.val = e.val + (count.val : Int) := by rw [hsum, hv]
  refine ⟨x, y, ?_, by omega, by omega, ?_, ?_, ?_⟩
  · unfold exponent_without_padding
    rw [hr, Std.bind_ok]
    change Std.bind (I128.Insts.CoreConvertFromU32.from count) _ = _
    rw [hi, Std.bind_ok, hy, Std.bind_ok]
  · unfold value
    rw [he, shift_value, hval]
  · intro h
    exact hx ((signed_natAbs _ neg).symm.trans (congrArg Int.natAbs h))
  · rw [← Int.natAbs_dvd_natAbs, signed_natAbs]
    have maxValue : core.num.U64.MAX.val = 2 ^ 64 - 1 := by decide
    exact fun dvd => ht nonzero (by omega) (Nat.mod_eq_zero_of_dvd dvd)

private theorem gap_checked (c : Contracts) (a b : I128)
    (al : -(2 ^ 64 : Int) ≤ a.val) (ah : a.val ≤ 2 ^ 64)
    (bl : -(2 ^ 64 : Int) ≤ b.val) (bh : b.val ≤ 2 ^ 64) :
    ∃ d gap, (a - b : Result I128) = .ok d ∧
      feelite_decnum.core.num.I128.unsigned_abs d = .ok gap ∧
      gap.val = (a.val - b.val).natAbs ∧
      separated_fixed_sum_cannot_fit gap = .ok (decide (78 ≤ (a.val - b.val).natAbs)) := by
  have bound : I128.min ≤ a.val - b.val ∧ a.val - b.val ≤ I128.max := by
    scalar_tac
  obtain ⟨d, hd, hv⟩ := checked (I128.sub_spec (x := a) (y := b) bound.1 bound.2)
  obtain ⟨gap, hg, hgv⟩ := c.unsignedAbsHolds d
  exact ⟨d, gap, hd, hg, by rw [hgv, hv], by rw [SeparatedSumBand.decide_pair, hgv, hv]⟩

private theorem strip_operand (c : Contracts) (a : ExactDecimalRef)
    (ha : a.coefficient.val.length ≤ 4) (hn : wordsValue a.coefficient.val ≠ 0) :
    ∃ x e,
      separated_sum.closure.Insts.CoreOpsFunctionFnTupleExactDecimalRefPairUint256I128.call () a =
        .ok (x, e) ∧
      -(2 ^ 64 : Int) ≤ e.val ∧ e.val ≤ 2 ^ 64 ∧
      value x e.val a.negative =
        decimalValue (signed (wordsValue a.coefficient.val) a.negative) a.exponent.val ∧
      signed (coefficientValue x) a.negative ≠ 0 ∧
      ¬ (10 : Int) ∣ signed (coefficientValue x) a.negative := by
  obtain ⟨words, run, magnitude⟩ := read_uint256_correct a.coefficient ha
  obtain ⟨x, e, strip, lo, hi, val, nz, reduced⟩ :=
    remove_padding c words (core.convert.num.FromI128I64.from a.exponent) a.negative
      (by rw [magnitude]; exact hn)
      (by rw [widened]; exact a.exponent.hBounds.1)
      (by rw [widened]; exact a.exponent.hBounds.2)
  refine ⟨x, e, ?_, lo, hi, ?_, nz, reduced⟩
  · simp only [separated_sum.closure.Insts.CoreOpsFunctionFnTupleExactDecimalRefPairUint256I128.call,
      run, Std.bind_ok, Std.lift, strip]
  · simpa only [value, magnitude, widened] using val

private theorem sum_stripped (c : Contracts) (sa sb : Slice U64) (a b : Uint256)
    (av : wordsValue sa.val = coefficientValue a) (bv : wordsValue sb.val = coefficientValue b)
    (ha : sa.val.length ≤ 4) (hb : sb.val.length ≤ 4)
    (ax bx : I64) (an bn : Bool) (e f : I128) (gap : U128)
    (lo : -(2 ^ 64 : Int) ≤ f.val) (hi : f.val ≤ 2 ^ 64)
    (ordered : f.val ≤ e.val) (hg : gap.val = (e.val - f.val).natAbs)
    (small : gap.val < 78) :
    Computes
      (sum ArrayU648.Insts.Feelite_decnumFixed_exactNormalizedWorkspace
        ⟨sa, ax, an⟩ ⟨sb, bx, bn⟩ (UScalar.cast .U32 gap) f
        (if an = bn then .Add else .Subtract))
      (value a e.val an + value b f.val bn) := by
  have cast : (UScalar.cast .U32 gap).val = gap.val :=
    by rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
  have evalue : f.val + ((UScalar.cast .U32 gap).val : Int) = e.val := by
    rw [cast, hg, Int.natAbs_of_nonneg (by omega)]
    omega
  have holds := small_gap c ⟨sa, ax, an⟩ ⟨sb, bx, bn⟩ (UScalar.cast .U32 gap) f
    ha hb lo hi (by rw [cast]; omega)
  simpa only [av, bv, value, evalue] using holds

theorem nonzero_sum_correct (c : Contracts) (a b : ExactDecimalRef)
    (ha : a.coefficient.val.length ≤ 4) (hb : b.coefficient.val.length ≤ 4)
    (na : wordsValue a.coefficient.val ≠ 0) (nb : wordsValue b.coefficient.val ≠ 0) :
    Computes (separated_sum a b (if a.negative = b.negative then .Add else .Subtract))
      (decimalValue (signed (wordsValue a.coefficient.val) a.negative) a.exponent.val +
        decimalValue (signed (wordsValue b.coefficient.val) b.negative) b.exponent.val) := by
  obtain ⟨x, e, hx, el, eh, vx, nx, tx⟩ := strip_operand c a ha na
  obtain ⟨y, f, hy, fl, fh, vy, ny, ty⟩ := strip_operand c b hb nb
  obtain ⟨delta, gap, hd, hg, gval, hstop⟩ := gap_checked c e f el eh fl fh
  unfold separated_sum
  simp only [hx, hy, hd, hg, hstop, Std.bind_ok, Std.uncurry_apply_pair, ← vx, ← vy]
  by_cases far : 78 ≤ (e.val - f.val).natAbs
  · rw [ite_eq_left (decide_eq_true far)]
    have no := largeGapNoStorage (signed (coefficientValue x) a.negative)
      (signed (coefficientValue y) b.negative) e.val f.val nx ny
      (by rw [signed_natAbs]; exact coefficient_bound x)
      (by rw [signed_natAbs]; exact coefficient_bound y) tx ty far
    exact ⟨.Err .Unrepresentable, rfl, ⟨no, trivial⟩, trivial⟩
  · rw [ite_eq_right (by simp [far])]
    obtain ⟨sa, hsa, activeA, va⟩ := operand_correct c ⟨x, a.exponent, a.negative⟩
    obtain ⟨sb, hsb, activeB, vb⟩ := operand_correct c ⟨y, b.exponent, b.negative⟩
    change ExactDecimalRef.from_wide x a.exponent a.negative = .ok _ at hsa
    change ExactDecimalRef.from_wide y b.exponent b.negative = .ok _ at hsb
    rw [hsa, Std.bind_ok, hsb, Std.bind_ok]
    simp only [Std.lift, Std.bind_ok]
    by_cases order : e ≥ f
    · rw [ite_eq_left order]
      exact sum_stripped c sa sb x y va vb activeA.1 activeB.1 a.exponent b.exponent
        a.negative b.negative e f gap fl fh (by scalar_tac) gval (by omega)
    · rw [ite_eq_right order, add_comm]
      have swap : (if a.negative = b.negative then radix_carry.LimbOp.Add else .Subtract) =
          (if b.negative = a.negative then .Add else .Subtract) := by
        by_cases h : a.negative = b.negative
        · simp only [ite_eq_left h, ite_eq_left h.symm]
        · simp only [ite_eq_right h, ite_eq_right (Ne.symm h)]
      rw [swap]
      apply sum_stripped c sb sa y x vb va activeB.1 activeA.1 b.exponent a.exponent
        b.negative a.negative f e gap el eh (by scalar_tac) _ (by omega)
      rw [gval, ← Int.natAbs_neg, neg_sub]

end Feelite.ExactDecimalArithmeticProof
