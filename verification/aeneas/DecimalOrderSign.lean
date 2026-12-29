import DecimalOrderSpec
import NumberComparison

namespace Feelite.DecimalOrder

open Aeneas Aeneas.Std
open feelite.number (Number)
open OrderRestatementView (IsNarrow WideReads stored)
open NumberCompareTarget (expectedSign numeratorAt)

private theorem cmp_sign (i : I8) (a b : Int) (h : i.val = Int.sign (a - b)) :
    core.cmp.impls.OrdI8.cmp i 0#i8 = compare a b := by
  change compare i.val (0 : Int) = compare a b
  have hneg : Int.sign (a - b) < 0 ↔ a < b := by
    rw [Int.sign_neg_iff]
    omega
  simp only [h, Int.compare_eq_ite_lt, hneg, Int.sign_pos_iff, Int.sub_pos]

private theorem ordering_is_le (o : Ordering) :
    feelite.core.cmp.Ordering.is_le o = Result.ok (decide (o ≠ .gt)) := by
  cases o <;> rfl

private theorem ordering_is_ge (o : Ordering) :
    feelite.core.cmp.Ordering.is_ge o = Result.ok (decide (o ≠ .lt)) := by
  cases o <;> rfl

private theorem ordering_is_lt (o : Ordering) :
    feelite.core.cmp.Ordering.is_lt o = Result.ok (decide (o = .lt)) := by
  cases o <;> rfl

private theorem ordering_is_gt (o : Ordering) :
    feelite.core.cmp.Ordering.is_gt o = Result.ok (decide (o = .gt)) := by
  cases o <;> rfl

theorem ordered_number (h : NumberMagnitude.Contracts) (op : feelite.eval.OrderedComparison)
    (x y : Number) (reads : ¬ (IsNarrow x ∧ IsNarrow y) → WideReads) :
    feelite.eval.Ordered.compare (.Number x y) op =
      .ok (.Boolean (DecimalOrderSpec.compareSign (DecimalOrderSpec.relation op)
        (expectedSign (stored x).1 (stored y).1))) := by
  obtain ⟨i, hcmp, hsign⟩ := NumberComparison.number_compare_correct h x y reads
  simp only [feelite.eval.Ordered.compare, hcmp, lift, bind_ok]
  change i.val = _ at hsign
  unfold expectedSign at hsign ⊢
  rw [cmp_sign i _ _ hsign]
  cases op <;> simp only [DecimalOrderSpec.relation, DecimalOrderSpec.compareSign, ordering_is_lt,
    ordering_is_le, ordering_is_gt, ordering_is_ge, bind_ok, Int.compare_eq_lt,
    Int.compare_eq_gt, Int.sign_neg_iff, Int.sign_pos_iff, sub_neg, sub_pos,
    Int.sign_nonpos_iff, Int.sign_nonneg_iff, sub_nonpos, sub_nonneg, not_lt, ne_eq]

theorem number_order : DecimalOrderSpec.NumberOrder := by
  intro h x y reads
  obtain ⟨i, hcmp, hsign⟩ := NumberComparison.number_compare_correct h x y reads
  dsimp only [expectedSign] at hsign
  simp only [feelite.eval.builtin_collection_equal.scalar_order, hcmp, lift, bind_ok]
  rw [cmp_sign i _ _ hsign]

private theorem sign_equality (a b : Int) :
    (match compare a b with
     | .lt => Result.ok false
     | .eq => Result.ok true
     | .gt => Result.ok false) =
      Result.ok (decide (Int.sign (a - b) = 0)) := by
  have signZero : Int.sign (a - b) = 0 ↔ a = b :=
    ⟨fun e => sub_eq_zero.mp (Int.eq_zero_of_sign_eq_zero e), by rintro rfl; simp⟩
  cases e : compare a b with
  | lt => rw [decide_eq_false (mt signZero.mp (Int.compare_eq_lt.mp e).ne)]
  | eq => rw [decide_eq_true (signZero.mpr (Int.compare_eq_eq.mp e))]
  | gt => rw [decide_eq_false (mt signZero.mp (Int.compare_eq_gt.mp e).ne')]

theorem scalar_equality : DecimalOrderSpec.ScalarEquality := by
  intro h x y reads
  simp only [feelite.eval.builtin_collection_equal.scalar_identical, number_order h x y reads,
    bind_ok, expectedSign]
  let q := min (stored x).1.exponent.val (stored y).1.exponent.val
  exact sign_equality (numeratorAt q (stored x).1) (numeratorAt q (stored y).1)

end Feelite.DecimalOrder
