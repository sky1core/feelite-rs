import TranscendentalIntervalKernelSpec
import DivisionCarry
import DivisionIncrement
import SignedSumAccumulatorOrder
import SignedSumAccumulatorLex

namespace Feelite.TranscendentalIntervalBasic

open Aeneas Aeneas.Std
open Feelite.TranscendentalIntervalKernelSpec
open Feelite.DivisionCorePremises (radix wordsValue wordsValue_lt)
open Feelite.DivisionProof (increment_slice_correct multiply_add_correct words_replicate_zero)
open feelite_decnum feelite_decnum.fixed_exp_log

open private compare_equal_width_correct from SignedSumAccumulatorOrder

private theorem slice_width (a : W7) : a.to_slice.val.length = 7 := by
  rw [Array.val_to_slice]
  exact a.property

private theorem V_from_slice (a : W7) (s : Slice U64) (h : s.val.length = 7) :
    V (Array.from_slice a s) = wordsValue s.val := by
  unfold V
  rw [Array.from_slice_val a s h]

private theorem combine_run {N : Usize} (a b : Array U64 N) (op : radix_carry.LimbOp) (carry : Bool) (out : Slice U64)
    (hrun : radix_carry.combine_equal_width.byOp a.to_slice b.to_slice op = .ok (carry, out)) :
    radix_carry.combine a b op = .ok (Array.from_slice a out, carry) := by
  unfold radix_carry.combine
  simp only [Array.to_slice_mut, Std.lift, Std.bind_ok]
  change Std.bind (radix_carry.combine_equal_width.byOp a.to_slice b.to_slice op) _ = _
  rw [hrun, Std.bind_ok]
  rfl

theorem add_at_width (combine : Combine radix_carry.combine_equal_width.byOp)
    {N : Usize} (a b : Array U64 N) (hfit : V a + V b < radix ^ N.val) :
    ∃ r, grid_add a b = .ok r ∧ V r = V a + V b := by
  have ha : a.to_slice.val.length = N.val := by rw [Array.val_to_slice]; exact a.property
  have hb : b.to_slice.val.length = N.val := by rw [Array.val_to_slice]; exact b.property
  obtain ⟨carry, out, hrun, hlen, hvalue⟩ :=
    (combine a.to_slice b.to_slice (ha.trans hb.symm)).1
  rw [ha] at hlen hvalue
  rw [Array.val_to_slice, Array.val_to_slice] at hvalue
  change wordsValue out.val + (if carry then radix ^ N.val else 0) = V a + V b at hvalue
  refine ⟨Array.from_slice a out, ?_, ?_⟩
  · simp only [grid_add, combine_run a b .Add carry out hrun, Std.bind_ok]
    rfl
  · rw [V, Array.from_slice_val a out hlen]
    cases carry <;> simp only [Bool.false_eq_true, ite_false, ite_true, Nat.add_zero] at hvalue <;>
      omega

theorem sub_at_width (combine : Combine radix_carry.combine_equal_width.byOp)
    {N : Usize} (a b : Array U64 N) :
    ∃ r, nonnegative_difference a b = .ok r ∧ V r = V a - V b := by
  have ha : a.to_slice.val.length = N.val := by rw [Array.val_to_slice]; exact a.property
  have hb : b.to_slice.val.length = N.val := by rw [Array.val_to_slice]; exact b.property
  obtain ⟨borrow, out, hrun, hlen, hvalue⟩ :=
    (combine a.to_slice b.to_slice (ha.trans hb.symm)).2
  rw [ha] at hlen hvalue
  rw [Array.val_to_slice, Array.val_to_slice] at hvalue
  change wordsValue out.val + V b = V a + (if borrow then radix ^ N.val else 0) at hvalue
  cases borrow with
  | false =>
    refine ⟨Array.from_slice a out, ?_, ?_⟩
    · simp only [nonnegative_difference, combine_run a b .Subtract false out hrun, Std.bind_ok]
      rfl
    · rw [V, Array.from_slice_val a out hlen]
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hvalue
      omega
  | true =>
    have hbound : wordsValue out.val < radix ^ N.val := by
      simpa only [hlen] using wordsValue_lt out.val
    have hzero : V a - V b = 0 := by
      simp only [ite_true] at hvalue
      omega
    refine ⟨Array.repeat N 0#u64, ?_, ?_⟩
    · simp only [nonnegative_difference, combine_run a b .Subtract true out hrun, Std.bind_ok]
      rfl
    · rw [hzero, V, Array.repeat_val, words_replicate_zero]

theorem add : AddStatement := by
  intro combine a b hfit
  exact add_at_width combine a b hfit

theorem sub : SubStatement := by
  intro combine a b
  exact sub_at_width combine a b

theorem mulWord : MulWordStatement := by
  intro mul a n hfit
  obtain ⟨carry, out, hrun, hlen, hvalue⟩ :=
    multiply_add_correct mul a.to_slice n 0#u64
  rw [slice_width a] at hlen hvalue
  rw [Array.val_to_slice] at hvalue
  change wordsValue out.val + carry.val * cap = V a * n.val + 0 at hvalue
  have hcarry : carry.val = 0 := by
    by_contra hn
    have hle : cap ≤ carry.val * cap := by
      simpa only [Nat.one_mul] using
        Nat.mul_le_mul_right cap (Nat.pos_of_ne_zero hn)
    omega
  refine ⟨Array.from_slice a out, ?_, ?_⟩
  · simp only [mul_word, Array.to_slice_mut, Std.lift, Std.bind_ok]
    change Std.bind (radix_carry.multiply_add a.to_slice n 0#u64) _ = _
    rw [hrun, Std.bind_ok]
    rfl
  · rw [V_from_slice a out hlen]
    simpa only [hcarry, Nat.zero_mul, Nat.add_zero] using hvalue

theorem plus : PlusStatement := by
  intro combine a b hlo hhi
  obtain ⟨lo, hlorun, hlov⟩ := add combine a.lo b.lo hlo
  obtain ⟨hi, hhirun, hhiv⟩ := add combine a.hi b.hi hhi
  refine ⟨⟨lo, hi⟩, ?_, ?_⟩
  · simp only [Interval.plus, hlorun, hhirun, Std.bind_ok]
  · change (⟨V lo, V hi⟩ : TranscendentalIntervalKernelMath.NI) = ⟨V a.lo + V b.lo, V a.hi + V b.hi⟩
    rw [hlov, hhiv]

theorem minus : MinusStatement := by
  intro combine a b
  obtain ⟨lo, hlorun, hlov⟩ := sub combine a.lo b.hi
  obtain ⟨hi, hhirun, hhiv⟩ := sub combine a.hi b.lo
  refine ⟨⟨lo, hi⟩, ?_, ?_⟩
  · simp only [Interval.nonnegative_minus, hlorun, hhirun, Std.bind_ok]
  · change (⟨V lo, V hi⟩ : TranscendentalIntervalKernelMath.NI) = ⟨V a.lo - V b.hi, V a.hi - V b.lo⟩
    rw [hlov, hhiv]

theorem timesWord : TimesWordStatement := by
  intro mul a n hlo hhi
  obtain ⟨lo, hlorun, hlov⟩ := mulWord mul a.lo n hlo
  obtain ⟨hi, hhirun, hhiv⟩ := mulWord mul a.hi n hhi
  refine ⟨⟨lo, hi⟩, ?_, ?_⟩
  · simp only [Interval.times_word, hlorun, hhirun, Std.bind_ok]
  · change (⟨V lo, V hi⟩ : TranscendentalIntervalKernelMath.NI) = ⟨n.val * V a.lo, n.val * V a.hi⟩
    rw [hlov, hhiv, Nat.mul_comm (V a.lo), Nat.mul_comm (V a.hi)]

theorem outward_correct :
    ∀ (lo hi : W7) (sticky : Bool), V hi + 1 < cap →
      ∃ r, outward lo hi sticky = .ok r ∧ r.lo = lo ∧
        V r.hi = V hi + (if sticky then 1 else 0) := by
  intro lo hi sticky hfit
  cases sticky with
  | false => exact ⟨⟨lo, hi⟩, rfl, rfl, (Nat.add_zero _).symm⟩
  | true =>
    obtain ⟨carry, out, hrun, hlen, hvalue⟩ := increment_slice_correct hi.to_slice
    rw [slice_width hi] at hlen hvalue
    rw [Array.val_to_slice] at hvalue
    change wordsValue out.val + (if carry then cap else 0) = V hi + 1 at hvalue
    refine ⟨⟨lo, Array.from_slice hi out⟩, ?_, rfl, ?_⟩
    · simp only [outward, ite_true, Array.to_slice_mut, Std.lift, Std.bind_ok]
      change Std.bind (radix_carry.add_one hi.to_slice) _ = _
      rw [hrun, Std.bind_ok]
      rfl
    · change V (Array.from_slice hi out) = V hi + 1
      rw [V_from_slice hi out hlen]
      cases carry <;> simp only [Bool.false_eq_true, ite_false, ite_true, Nat.add_zero] at hvalue <;>
        omega

private theorem divide_slice (divide : DivideWord div_word.div_word_in_place)
    (a : W7) (d : U64) (hd : 0 < d.val) :
    ∃ rem q, div_word.div_word_in_place a.to_slice d = .ok (rem, q) ∧
      V (Array.from_slice a q) = V a / d.val ∧ rem.val = V a % d.val := by
  obtain ⟨rem, q, hrun, hlen, hvalue, hrem⟩ := divide a.to_slice d hd
  rw [slice_width a] at hlen
  rw [Array.val_to_slice] at hvalue
  change V a = wordsValue q.val * d.val + rem.val at hvalue
  refine ⟨rem, q, hrun, ?_, ?_⟩
  · rw [V_from_slice a q hlen, hvalue, Nat.add_comm, Nat.mul_comm (wordsValue q.val),
      Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hrem, Nat.zero_add]
  · rw [hvalue, Nat.add_comm, Nat.mul_comm (wordsValue q.val), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hrem]

theorem dividedByWord : DividedByWordStatement := by
  intro divide a d hd hfit
  obtain ⟨_, qlo, hlorun, hlov, _⟩ := divide_slice divide a.lo d hd
  obtain ⟨rem, qhi, hhirun, hhiv, hrem⟩ := divide_slice divide a.hi d hd
  have hq : V (Array.from_slice a.hi qhi) + 1 < cap := by
    rw [hhiv]
    exact (Nat.add_le_add_right (Nat.div_le_self _ _) 1).trans_lt hfit
  have hzero : rem = 0#u64 ↔ V a.hi % d.val = 0 := by
    simpa only [hrem, show (0#u64).val = 0 from rfl] using UScalar.eq_equiv rem 0#u64
  have hsticky : (rem != 0#u64) = decide (V a.hi % d.val ≠ 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, decide_eq_true_eq, ne_eq, hzero]
  obtain ⟨r, hrun, hlo, hhi⟩ :=
    outward_correct (Array.from_slice a.lo qlo) (Array.from_slice a.hi qhi) (rem != 0#u64) hq
  refine ⟨r, ?_, ?_⟩
  · simp only [Interval.divided_by_word, Array.to_slice_mut, Std.lift, Std.bind_ok]
    change Std.bind (div_word.div_word_in_place a.lo.to_slice d) _ = _
    rw [hlorun, Std.bind_ok]
    change Std.bind (div_word.div_word_in_place a.hi.to_slice d) _ = _
    rw [hhirun, Std.bind_ok]
    exact hrun
  · rw [hsticky, hhiv] at hhi
    change (⟨V r.lo, V r.hi⟩ : TranscendentalIntervalKernelMath.NI) =
      ⟨V a.lo / d.val, TranscendentalIntervalKernelMath.up (V a.hi) d.val⟩
    rw [hlo, hlov, hhi, TranscendentalIntervalKernelMath.up]
    by_cases hz : V a.hi % d.val = 0 <;> simp [hz]

theorem compare_at_width (comparison : SignedSumAccumulatorSpec.Comparison)
    {N : Usize} (a b : Array U64 N) :
    payload.compare_equal_width core.cmp.OrdU64 a.to_slice b.to_slice = .ok (compare (V a) (V b)) := by
  have ha : a.to_slice.val.length = N.val := by rw [Array.val_to_slice]; exact a.property
  have hb : b.to_slice.val.length = N.val := by rw [Array.val_to_slice]; exact b.property
  simpa only [Array.val_to_slice, V] using
    compare_equal_width_correct comparison SignedSumAccumulator.lexical a.to_slice b.to_slice
      (ha.trans hb.symm)

theorem compare : CompareStatement := by
  intro comparison a b
  exact compare_at_width comparison a b

#print axioms add
#print axioms sub
#print axioms mulWord
#print axioms plus
#print axioms minus
#print axioms timesWord
#print axioms dividedByWord
#print axioms compare
#print axioms outward_correct

end Feelite.TranscendentalIntervalBasic
