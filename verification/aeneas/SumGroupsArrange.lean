import SumGroupsSpec
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace Feelite.SumGroups

open SumGroupsSpec
open SumBandFoldSpec (total)
open DivisionSpec (exactValue)

theorem order : OrderStatement := by
  intro ys
  let le : Decimal → Decimal → Bool := fun a b => decide (a.exponent.val ≤ b.exponent.val)
  refine ⟨(terms ys).mergeSort le, List.mergeSort_perm _ _, ?_⟩
  have compareTrans (a b c : Decimal) : le a b → le b c → le a c := by
    intro hab hbc
    exact decide_eq_true (Int.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
  have compareTotal (a b : Decimal) : le a b || le b a := by
    rcases Int.le_total a.exponent.val b.exponent.val with hab | hba
    · simp [le, hab]
    · simp [le, hba]
  exact (List.pairwise_mergeSort compareTrans compareTotal _).imp fun h => of_decide_eq_true h

private theorem converted_terms {xs ys : Group} (h : Converted xs ys) :
    total (terms ys) = total xs ∧ ∀ z ∈ terms ys, Reduced z := by
  induction h with
  | nil => exact ⟨rfl, fun _ hz => nomatch hz⟩
  | @cons x y xs ys hxy _ ih =>
    have filtered : terms (y :: ys) =
        if magnitude y ≠ 0 then y :: terms ys else terms ys := by
      by_cases hy : magnitude y = 0 <;> simp [terms, hy]
    rw [filtered]
    by_cases hy : magnitude y = 0
    · rw [ite_eq_right (fun h => h hy)]
      have hyValue : exactValue y = 0 := by
        change DivisionSpec.coefficientValue y.coefficient = 0 at hy
        simp [exactValue, DivisionSpec.decimalValue, hy]
      have hx : exactValue x = 0 := hxy.exact.symm.trans hyValue
      exact ⟨by simpa only [total, List.map_cons, List.sum_cons, hx, zero_add] using ih.1, ih.2⟩
    · rw [ite_eq_left hy]
      refine ⟨?_, ?_⟩
      · simpa only [total, List.map_cons, List.sum_cons, hxy.exact] using
          congrArg (exactValue x + ·) ih.1
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hxy.nonzero (fun hx => hy ((congrArg magnitude (hxy.zero hx)).trans hx))
        · exact ih.2 z hz

theorem terms_correct : TermsStatement := by
  intro xs ys zs converted arranged
  obtain ⟨permutation, _⟩ := arranged
  obtain ⟨sum, reduced⟩ := converted_terms converted
  refine ⟨?_, (List.Perm.sum_eq (permutation.map exactValue)).trans sum, ?_⟩
  · rw [permutation.length_eq, converted.length_eq]
    exact List.length_filter_le _ _
  · intro z hz
    exact reduced z (permutation.mem_iff.mp hz)

end Feelite.SumGroups
