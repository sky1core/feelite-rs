import SquareRootMidpointSpec
import Mathlib.Tactic.Ring

namespace Feelite.SquareRootMidpoint

open SquareRootMidpointSpec

private theorem leadingZero {k a b : Nat} {sticky : Bool}
    (leading : AggregateDecimalDownshiftSpec.Leading k a b sticky) :
    a = 0 ↔ b = 0 ∧ sticky = false := by
  obtain ⟨tail, split, _, hsticky⟩ := leading
  constructor
  · intro ha
    have hscale : 0 < 10 ^ k := Nat.pow_pos (by decide)
    have hpair : b * 10 ^ k = 0 := by omega
    have hb := (Nat.mul_eq_zero.mp hpair).resolve_right (Nat.ne_of_gt hscale)
    have htail : tail = 0 := by omega
    exact ⟨hb, by simp [hsticky, htail]⟩
  · rintro ⟨rfl, hs⟩
    have htail : tail = 0 := by simpa [hsticky] using hs
    simp [htail] at split
    omega

theorem ready : ReadyStatement := by
  intro d r b k a sticky parts u q t used hu hbound hused
  have hscale : 0 < 10 ^ k := Nat.pow_pos (by decide)
  have htail : r.val * 10 ^ k + a < den d k := by
    have hmul := Nat.mul_le_mul_right (10 ^ k) (Nat.succ_le_of_lt parts.remainder)
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at hmul
    have ha := parts.tail
    unfold den
    omega
  have hden : 0 < den d k := by omega
  have hnum : num u d r k a =
      den d k * q ^ 2 + t * den d k + (r.val * 10 ^ k + a) := by
    rw [num, den, hu]
    ring
  have hexact : num u d r k a = den d k * q ^ 2 ↔ t = 0 ∧ r.val = 0 ∧ a = 0 := by
    constructor
    · intro heq
      have ht : t * den d k = 0 := by omega
      have hr : r.val * 10 ^ k = 0 := by omega
      exact ⟨(Nat.mul_eq_zero.mp ht).resolve_right (Nat.ne_of_gt hden),
        (Nat.mul_eq_zero.mp hr).resolve_right (Nat.ne_of_gt hscale), by omega⟩
    · rintro ⟨ht, hr, ha⟩
      rw [hnum]
      simp [ht, hr, ha]
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · have hsquare : (q + 1) ^ 2 = q ^ 2 + (2 * q + 1) := by ring
    have hmul := Nat.mul_le_mul_right (den d k) hbound
    rw [hsquare, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_comm (den d k) (2 * q)]
    omega
  · simp only [isExact, decide_eq_true_eq, hused, hexact, leadingZero parts.leading]

end Feelite.SquareRootMidpoint
