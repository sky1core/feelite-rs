import SampleVarianceMomentSpec
import DivisionNormalize

namespace Feelite.SampleVarianceMoment

open SampleVarianceMomentSpec
open Aeneas.Std
open DivisionSpec (FixedExactDecimal coefficientValue decimalValue exactValue)
open DivisionProof (decimalValue_eq exactValue_zero_iff)

private theorem decimal_add (x y e : Int) :
    decimalValue (x + y) e = decimalValue x e + decimalValue y e := by
  simp only [decimalValue_eq, Int.cast_add, add_mul]

private theorem decimal_square (x e : Int) :
    decimalValue (x ^ 2) (2 * e) = decimalValue x e ^ 2 := by
  rw [decimalValue_eq, decimalValue_eq, Int.cast_pow, two_mul,
    zpow_add₀ (by decide : (10 : ℚ) ≠ 0)]
  simp only [pow_two]
  ac_rfl

private theorem fold_from (xs : List FixedExactDecimal) (b : I64) (initial : Int × Int)
    (value : ∀ x ∈ nonzero xs, decimalValue (aligned b x) b.val = exactValue x) :
    let st := (samples xs b).foldl (fun state y => (state.1 + y, state.2 + y ^ 2)) initial
    decimalValue st.1 b.val = decimalValue initial.1 b.val + total xs ∧
      decimalValue st.2 (2 * b.val) = decimalValue initial.2 (2 * b.val) + squares xs := by
  induction xs generalizing initial with
  | nil => simp [samples, nonzero, total, squares]
  | cons x xs ih =>
    have tailValue : ∀ y ∈ nonzero xs, decimalValue (aligned b y) b.val = exactValue y := by
      intro y hy
      have ⟨member, nonzeroCoefficient⟩ := List.mem_filter.mp hy
      exact value y (List.mem_filter.mpr ⟨List.mem_cons_of_mem x member, nonzeroCoefficient⟩)
    by_cases zero : coefficientValue x.coefficient = 0
    · have filtered : samples (x :: xs) b = samples xs b := by
        simp [samples, nonzero, zero]
      have xValue := (exactValue_zero_iff x).2 zero
      simpa only [filtered, total, squares, List.map_cons, List.sum_cons,
        xValue, zero_pow (by decide : (2 : Nat) ≠ 0), zero_add] using ih initial tailValue
    · have filtered : samples (x :: xs) b = aligned b x :: samples xs b := by
        simp [samples, nonzero, zero]
      have xValue := value x (by simp [nonzero, zero])
      have hfold := ih (initial.1 + aligned b x, initial.2 + aligned b x ^ 2) tailValue
      dsimp only at hfold
      rw [decimal_add, xValue, decimal_add, decimal_square, xValue] at hfold
      simpa only [filtered, List.foldl_cons, total, squares, List.map_cons,
        List.sum_cons, add_assoc] using hfold

theorem fold_correct : FoldStatement := by
  intro xs b value
  simpa only [folded, decimalValue_eq 0, Int.cast_zero, zero_mul, zero_add] using
    fold_from xs b (0, 0) value

end Feelite.SampleVarianceMoment
