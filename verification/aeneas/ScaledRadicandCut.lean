import ScaledRadicandSpec
import AggregateDecimalDownshiftDiscard

namespace Feelite.ScaledRadicand

open Aeneas Aeneas.Std
open DivisionCorePremises (wordsValue)
open RestoringSquareRootSpec (Words)
open ScaledRadicandSpec

theorem cut : CutStatement := by
  intro contracts s k
  by_cases zero : k.val = 0
  · refine ⟨s, 0, 0#u64, false, ?_⟩
    refine ⟨?_, le_rfl, ?_, ?_, ?_⟩
    · rw [ite_eq_left zero]
      exact ⟨rfl, rfl, rfl⟩
    · rw [zero, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
    · rw [zero, Nat.pow_zero]
      exact Nat.zero_lt_one
    · refine ⟨0, ?_, ?_, rfl⟩
      · change 100 * 0 = 0 * 10 ^ k.val + 0
        rw [Nat.zero_mul]
      · rw [zero, Nat.pow_zero]
        exact Nat.zero_lt_one
  · obtain ⟨out, q, run, output⟩ := AggregateDecimalDownshift.discard contracts s k (Nat.pos_of_ne_zero zero)
    obtain ⟨length, trimmed, a, value, bound, leading⟩ := output
    have prefixLength : (q.val.take out.used.val).length ≤ s.val.length := by
      rw [List.length_take, Nat.min_eq_left trimmed.1, ← length]
      exact trimmed.1
    let w : Words := Slice.from (q.val.take out.used.val) (prefixLength.trans s.property)
    have prefixValue : w.val = q.val.take out.used.val := Slice.from_val _ _
    refine ⟨w, a, out.leading_two, out.sticky, ?_⟩
    refine ⟨?_, ?_, ?_, bound, leading⟩
    · rw [ite_eq_right zero]
      exact ⟨out, q, run, ⟨length, trimmed, a, value, bound, leading⟩, prefixValue, rfl, rfl⟩
    · rw [prefixValue]
      exact prefixLength
    · rw [prefixValue, trimmed.value]
      exact value

end Feelite.ScaledRadicand
