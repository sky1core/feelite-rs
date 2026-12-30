import AggregateDigitStreamSpec

namespace Feelite.AggregateDigitStream

open AggregateDigitStreamSpec
open DivisionCorePremises (radix capacity)

private theorem le_of_close_multiples {a b step d : Nat}
    (ha : step ∣ a) (hb : step ∣ b) (hd : d < step)
    (h : 2 * a ≤ 2 * b + d) : a ≤ b := by
  apply Nat.not_lt.mp
  intro hlt
  have hgap := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub ha hb)
  omega

theorem overflow_correct : Overflow := by
  intro n d places ticks _ hd hplaces hinexact hUpper hLower c z hticks
  by_cases hz : z < 20
  · apply Nat.not_lt.mp
    intro hc
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (fun h => hinexact (by simp [h]))
    have hpow : 10 ^ z ≤ 10 ^ 19 := Nat.pow_le_pow_right (by decide +kernel) (by omega)
    have hsize : ticks * d ≤ capacity * 10 ^ 19 * radix := by
      rw [hticks]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_lt hc) hpow) (Nat.le_of_lt hd)
    have hgap : 2 * (ticks * d) + d < 2 * (n * 10 ^ places) := calc
      2 * (ticks * d) + d ≤ 2 * (capacity * 10 ^ 19 * radix) + radix :=
        Nat.add_le_add (Nat.mul_le_mul_left 2 hsize) (Nat.le_of_lt hd)
      _ < 2 * 10 ^ 118 := by decide +kernel
      _ ≤ 2 * (n * 10 ^ places) :=
        Nat.mul_le_mul_left 2 (by
          simpa only [Nat.one_mul] using
            Nat.mul_le_mul hn (Nat.pow_le_pow_right (by decide +kernel) hplaces))
    exact (Nat.not_lt_of_ge hLower) hgap
  · have hstep : d < 10 ^ 20 := Nat.lt_trans hd (by decide +kernel)
    have hrounded : 10 ^ 20 ∣ ticks * d := by
      rw [hticks]
      exact Nat.dvd_mul_right_of_dvd
        (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 10 (by omega)) c) d
    have hscaled : 10 ^ 20 ∣ n * 10 ^ places :=
      Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 10 (by omega)) n
    have heq : ticks * d = n * 10 ^ places :=
      Nat.le_antisymm (le_of_close_multiples hrounded hscaled hstep hUpper)
        (le_of_close_multiples hscaled hrounded hstep hLower)
    exact (hinexact (heq ▸ Nat.dvd_mul_left d ticks)).elim

end Feelite.AggregateDigitStream
