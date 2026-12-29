import MeanQuotientSpec

namespace Feelite.MeanQuotient

open Aeneas.Std
open MeanQuotientSpec
open AggregateDecimalExpansionSpec (First blocks numerator)
open DivisionCorePremises (wordsValue)

private theorem first_at_one {n d k j : Nat} (first : First n d k j) (one : d = 1) :
    j = 0 := by
  by_contra nonzero
  exact first.earlier 0 (Nat.pos_of_ne_zero nonzero) (one ▸ one_dvd _)

private theorem blocks_mono {i j : Nat} (h : i ≤ j) : blocks i ≤ blocks j :=
  Nat.div_le_div_right (Nat.add_le_add_right h 18)

private theorem exact_ticks {n d q j : Nat} {e t : Int}
    (lower : t ≤ e - (j : Int)) (quotient : n * 10 ^ j = q * d) :
    n * 10 ^ (e - t).toNat = ticks q (e - (j : Int)) t * d := by
  have exponent : j + (e - (j : Int) - t).toNat = (e - t).toNat := by omega
  rw [← exponent, pow_add, ← Nat.mul_assoc, quotient, ticks, Nat.mul_right_comm]

theorem up : UpStatement := by
  intro value w r d e t remainder target result
  have positive : 0 < d.val := Nat.zero_lt_of_lt remainder
  have backward : (t - e).toNat = 0 := Int.toNat_of_nonpos (sub_nonpos.mpr target)
  obtain ⟨j, v, u, first, expanded, earlier, exactRun | roundedRun⟩ := result
  · obtain ⟨zero, lower, upper, quotient⟩ := exactRun
    have width : v.val.length ≤ w.val.length + extra d e t := by
      by_cases one : d.val = 1
      · have initial := first_at_one first one
        simpa [extra, one, not_lt.mpr target, initial, blocks] using expanded.length
      · have expandedWidth := expanded.length.trans
          (Nat.add_le_add_left (blocks_mono first.limit) w.val.length)
        have reserved := expandedWidth.trans (Nat.le_succ _)
        simpa [extra, one, Nat.add_assoc] using reserved
    refine ⟨v, e - (j : Int), ?_, lower, upper, width, ?_⟩
    · exact ⟨j, v, u, first, expanded, earlier, Or.inl ⟨zero, rfl, rfl⟩⟩
    · have integerNearest := value.2 _ _ _ positive (exact_ticks lower quotient)
      simpa only [Best, backward, pow_zero, Nat.mul_one] using integerNearest
  · obtain ⟨nonzero, atTarget, c, inc, out, decision, applied, width, nearest⟩ := roundedRun
    have notOne : d.val ≠ 1 := by
      have bound := expanded.bound
      omega
    have reserved : out.val.length ≤ w.val.length + extra d e t := by
      simpa [extra, notOne, Nat.add_assoc] using width
    refine ⟨out, t, ?_, le_rfl, target, reserved, ?_⟩
    · exact ⟨j, v, u, first, expanded, earlier,
        Or.inr ⟨nonzero, atTarget, rfl, c, inc, decision, applied⟩⟩
    · simpa only [Best, ticks, backward, sub_self, Int.toNat_zero, pow_zero, Nat.mul_one]
        using nearest

end Feelite.MeanQuotient
