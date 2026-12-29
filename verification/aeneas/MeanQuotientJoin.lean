import MeanQuotientSpec
import AggregateDecimalExpansionProof

namespace Feelite.MeanQuotient

open Aeneas.Std
open DivisionSpec (FitsI64)
open MeanQuotientSpec

private theorem exponent_fits (e : I64) (t : I32) {f : Int} (lo : t.val ≤ f)
    (hi : f ≤ max e.val t.val) : FitsI64 f := by
  have he : FitsI64 e.val := e.hBounds
  have ht : -(2 ^ 31 : Int) ≤ t.val ∧ t.val < (2 ^ 31 : Int) := t.hBounds
  unfold FitsI64 at *
  omega

theorem composed (value : ValueStatement) (empty : EmptyStatement) (start : StartStatement)
    (space : SpaceStatement) (down : DownStatement) (up : UpStatement)
    (refusal : RefusalStatement) : Statement := by
  intro contracts s d e t positive capacity
  split
  · next zero => exact empty s d e.val t.val zero positive
  obtain ⟨w, r, initial⟩ := start contracts.1 contracts.2.1 s d positive
  refine ⟨w, r, initial, ?_, ?_⟩
  · intro longer infinite
    have growing : t.val ≤ e.val := by omega
    have large := AggregateDecimalExpansion.reject _ _ _ positive (U64.lt_succ_max d) longer infinite
    exact refusal _ _ _ _ positive growing large
  intro allowed
  obtain ⟨reduceRoom, growRoom⟩ := space s d w r e t initial capacity
  by_cases smaller : e.val < t.val
  · obtain ⟨room, p, nonzero, places⟩ := reduceRoom smaller
    obtain ⟨out, path, length, nearest⟩ := down contracts.1 w r d p initial.bound nonzero room
    have hi := le_max_right e.val t.val
    refine ⟨out, t.val, ?_, le_rfl, hi, exponent_fits e t le_rfl hi, ?_, value.1 _ _ _ le_rfl, ?_⟩
    · rw [Path, ite_eq_left smaller]
      exact ⟨rfl, p, places, path⟩
    · have extraWord : 1 ≤ extra d e.val t.val := by
        have spare : d.val ≠ 1 ∨ e.val < t.val := Or.inr smaller
        rw [extra, ite_eq_left spare]
        omega
      exact length.trans (Nat.add_le_add initial.width extraWord)
    · have shift : (e.val - t.val).toNat = 0 := by omega
      simpa only [Best, ticks, sub_self, Int.toNat_zero, pow_zero, Nat.mul_one, shift,
        initial.value, places] using nearest
  · have growing : t.val ≤ e.val := le_of_not_gt smaller
    rcases AggregateDecimalExpansion.statement contracts.2.2 w r d e.val t.val initial.bound growing
        (growRoom growing) with rejected | run
    · obtain ⟨longer, infinite, _⟩ := rejected
      rw [initial.value] at allowed
      exact False.elim (allowed.elim (Nat.not_le_of_lt longer) infinite)
    obtain ⟨out, f, path, lo, hi, length, nearest⟩ := up value w r d e.val t.val initial.bound growing run
    have bound := hi.trans (le_max_left e.val t.val)
    refine ⟨out, f, ?_, lo, bound, exponent_fits e t lo bound,
      length.trans (Nat.add_le_add_right initial.width _), value.1 _ _ _ lo, ?_⟩
    · rw [Path, ite_eq_right smaller]
      exact path
    · rw [initial.value]
      exact nearest

end Feelite.MeanQuotient
