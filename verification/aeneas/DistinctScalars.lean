import RestatementView
import DecimalOrderSign
import DecimalStorage
import DistinctTraversal

namespace Feelite.DistinctScalars

open Aeneas Aeneas.Std
open RestatementView
open feelite.feelite_decnum.fixed_exact.normalized (FixedExactDecimal)
open DecimalStorage (Fits)
open NumberCompareTarget (numeratorAt)
open DistinctOrder (Tree Head deepCmp forestCmp headKey)
open DistinctTraversal (index)
open feelite.eval.builtin_collection_equal (scalar_order)
open feelite.number (Number)

private theorem scale (a : FixedExactDecimal) (e : ℤ) (le : e ≤ a.exponent.val) :
    RestatementView.value a = (numeratorAt e a : ℚ) * 10 ^ e := by
  unfold RestatementView.value numeratorAt
  push_cast
  rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr le),
    mul_assoc (ite _ _ _) ((10 : ℚ) ^ (a.exponent.val - e)) (10 ^ e),
    ← zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0), sub_add_cancel]
  change _ = (if a.negative then -(RestatementView.coefficientValue a : ℚ)
              else (RestatementView.coefficientValue a : ℚ)) * _
  cases a.negative <;> simp

private theorem scaled_order (a b : ℤ) (x y m : ℚ) (pos : 0 < m)
    (left : x = (a : ℚ) * m) (right : y = (b : ℚ) * m) :
    compare a b = compare x y := by
  rw [left, right]
  rcases lt_trichotomy a b with lt | rfl | gt
  · rw [Int.compare_eq_lt.mpr lt, compare_lt_iff_lt.mpr
      (mul_lt_mul_of_pos_right (by exact_mod_cast lt : (a : ℚ) < b) pos)]
  · simp
  · rw [Int.compare_eq_gt.mpr gt, compare_gt_iff_gt.mpr
      (mul_lt_mul_of_pos_right (by exact_mod_cast gt : (b : ℚ) < a) pos)]

theorem numeric :
    ∀ (_h : NumberMagnitude.Contracts) (x y : Number),
      (WideReads ∨ IsNarrow x ∧ IsNarrow y) →
      scalar_order (.Number x) (.Number y) =
        .ok (some (compare (RestatementView.value (stored x).1) (RestatementView.value (stored y).1))) := by
  intro h x y reads
  have access : ¬ (OrderRestatementView.IsNarrow x ∧ OrderRestatementView.IsNarrow y) →
      OrderRestatementView.WideReads := by
    intro wide
    exact reads.elim id (fun narrow => (wide narrow).elim)
  rw [DecimalOrder.number_order h x y access]
  let q := min (stored x).1.exponent.val (stored y).1.exponent.val
  change Result.ok (some (compare (numeratorAt q (stored x).1) (numeratorAt q (stored y).1))) =
    Result.ok (some (compare (RestatementView.value (stored x).1) (RestatementView.value (stored y).1)))
  rw [scaled_order _ _ _ _ ((10 : ℚ) ^ q) (zpow_pos (by norm_num) q)
    (scale (stored x).1 q (min_le_left ..)) (scale (stored y).1 q (min_le_right ..))]

abbrev InRange (x : Number) := Fits 76 (RestatementView.value (stored x).1)

noncomputable def tick (x : Number) (ok : InRange x) : ℤ := (DecimalStorage.grid ok).choose

theorem ticks (x : Number) (ok : InRange x) :
    RestatementView.value (stored x).1 = (tick x ok : ℚ) * 10 ^ (-(76 : ℤ)) := by
  rw [tick, ← (DecimalStorage.grid ok).choose_spec, zpow_neg]
  change RestatementView.value (stored x).1 = RestatementView.value (stored x).1 * (10 : ℚ) ^ (76 : ℕ) *
    ((10 : ℚ) ^ (76 : ℕ))⁻¹
  rw [mul_inv_cancel_right₀ (by positivity)]

def scalar (h : Head) : Tree := .node h .nil

private theorem number_index (a b : ℤ) :
    index (scalar (.number a)) (scalar (.number b)) = compare a b := by
  rw [DistinctTraversal.index_exact]
  simp only [DistinctOrder.indexCmp, scalar, DistinctOrder.usage, DistinctOrder.forestUsage,
    Head.bytes, deepCmp, headKey, forestCmp]
  change ((compare a b).then .eq).then .eq = compare a b
  cases compare a b <;> rfl

theorem index_number :
    ∀ (_h : NumberMagnitude.Contracts) (x y : Number) (a : InRange x) (b : InRange y),
      (WideReads ∨ IsNarrow x ∧ IsNarrow y) →
      scalar_order (.Number x) (.Number y) =
        .ok (some (index (scalar (.number (tick x a))) (scalar (.number (tick y b))))) := by
  intro h x y a b reads
  exact (numeric h x y reads).trans (by
    rw [number_index, scaled_order _ _ _ _ _ (by positivity) (ticks x a) (ticks y b)])

theorem numeric_identity (x y : Number) (a : InRange x) (b : InRange y) :
    index (scalar (.number (tick x a))) (scalar (.number (tick y b))) = .eq ↔
      RestatementView.value (stored x).1 = RestatementView.value (stored y).1 := by
  rw [number_index, scaled_order _ _ _ _ _ (by positivity) (ticks x a) (ticks y b),
    compare_eq_iff_eq]

theorem booleans (law : ∀ a b, Bool.Insts.CoreCmpOrd.cmp a b = .ok (compare a b))
    (a b : Bool) :
    scalar_order (.Boolean a) (.Boolean b) =
      .ok (some (index (scalar (.boolean a)) (scalar (.boolean b)))) := by
  simp only [scalar_order, law, Std.bind_ok]
  rw [DistinctTraversal.index_exact]
  cases a <;> cases b <;> simp only [DistinctOrder.indexCmp, scalar, deepCmp, forestCmp] <;> rfl

theorem text (a b : alloc.rcs.arc.Arc Str) (s t : String)
    (law : alloc.rcs.arc.Arc.Insts.CoreCmpOrd.cmp alloc.alloc.Global feelite.Str.Insts.CoreCmpOrd a b =
      .ok (compare (ContextKeys.bytes s) (ContextKeys.bytes t))) :
    scalar_order (.String a) (.String b) = .ok (some (compare s.toList t.toList)) ∧
    (scalar_order (.String a) (.String b) = .ok (some .eq) ↔ s = t) := by
  simp only [scalar_order, law, Std.bind_ok, Result.ok.injEq, Option.some.injEq]
  exact ⟨ContextKeys.byte_compare_eq_scalar s t,
    Std.LawfulEqOrd.compare_eq_iff_eq.trans (ContextKeys.byte_equal_iff s t)⟩

end Feelite.DistinctScalars

#print axioms Feelite.DistinctScalars.numeric
#print axioms Feelite.DistinctScalars.ticks
#print axioms Feelite.DistinctScalars.index_number
#print axioms Feelite.DistinctScalars.numeric_identity
#print axioms Feelite.DistinctScalars.booleans
#print axioms Feelite.DistinctScalars.text
