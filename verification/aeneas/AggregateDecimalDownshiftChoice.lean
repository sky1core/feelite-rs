import AggregateDecimalDownshiftSpec
import Mathlib.Tactic.Ring

namespace Feelite.AggregateDecimalDownshift

open AggregateDecimalDownshiftSpec
open Aeneas Aeneas.Std
open DivisionCorePremises (wordsValue)
open feelite_decnum

private theorem increment (q rem den : Nat) :
    let mid := compare (2 * rem) den
    round.half_even_increment (decide (mid = .gt)) (decide (mid = .eq))
      (decide (q % 2 = 1)) = .ok (up q rem den) := by
  intro mid
  rcases lt_trichotomy (2 * rem) den with h | h | h
  · simp [mid, Nat.compare_eq_lt.mpr h, round.half_even_increment, up,
      Nat.not_lt_of_ge h.le, Ne.symm h.ne]
  · simp [mid, h, round.half_even_increment, up]
  · simp [mid, Nat.compare_eq_gt.mpr h, round.half_even_increment, up, h]

theorem composed (discard : DiscardStatement) (midpoint : MidpointStatement)
    (nearest : RoundStatement) : Statement := by
  intro c s p d r hp hr
  obtain ⟨out, q, run, width, trim, u, division, bound, lead⟩ := discard c s p hp
  let rem := d.val * u + r.val
  let den := d.val * 10 ^ p.val
  have small : rem < den := by
    calc
      _ < d.val * u + d.val := Nat.add_lt_add_left hr _
      _ = d.val * (u + 1) := (Nat.mul_succ ..).symm
      _ ≤ den := Nat.mul_le_mul_left _ bound
  have original : wordsValue s.val * d.val + r.val = wordsValue q.val * den + rem := by
    rw [division]
    unfold den rem
    ring
  refine ⟨out, q, _, up (wordsValue q.val) rem den, run,
    ⟨width, trim, u, division, bound, lead⟩, midpoint out _ _ _ _ hp bound hr lead, ?_⟩
  dsimp only
  rw [trim.value, original]
  exact ⟨increment _ _ _, nearest _ _ _ small⟩

end Feelite.AggregateDecimalDownshift
