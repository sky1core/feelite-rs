import AggregateDecimalExpansionSpec

namespace Feelite.AggregateDecimalExpansion

open AggregateDecimalExpansionSpec

private theorem dvd_at_bounded_place (a n d : Nat) (positive : 0 < d)
    (bound : d < 2 ^ (a + 1)) (finite : Terminates n d) : d ∣ n * 10 ^ a := by
  induction a generalizing d with
  | zero =>
    have unit : d = 1 := by omega
    simp [unit]
  | succ a ih =>
    by_cases coprime : d.Coprime 10
    · obtain ⟨i, divides⟩ := finite
      exact Nat.dvd_mul_right_of_dvd ((coprime.pow_right i).dvd_of_dvd_mul_right divides) _
    · have gcdPositive : 0 < d.gcd 10 := Nat.gcd_pos_of_pos_left 10 positive
      have gcdLarge : 2 ≤ d.gcd 10 := by
        change d.gcd 10 ≠ 1 at coprime
        omega
      have gcdDivides := Nat.gcd_dvd_left d 10
      let q := d / d.gcd 10
      have factor : q * d.gcd 10 = d := Nat.div_mul_cancel gcdDivides
      have qPositive : 0 < q := Nat.div_pos (Nat.le_of_dvd positive gcdDivides) gcdPositive
      have qBound : q < 2 ^ (a + 1) := by
        apply (Nat.div_lt_iff_lt_mul gcdPositive).2
        exact bound.trans_le (by
          rw [Nat.pow_succ 2 (a + 1)]
          exact Nat.mul_le_mul_left _ gcdLarge)
      have qFinite : Terminates n q := by
        obtain ⟨i, divides⟩ := finite
        have qDivides : q ∣ d := ⟨d.gcd 10, factor.symm⟩
        exact ⟨i, qDivides.trans divides⟩
      rw [← factor, pow_succ, ← Nat.mul_assoc]
      exact Nat.mul_dvd_mul (ih q qPositive qBound qFinite) (Nat.gcd_dvd_right d 10)

theorem termination : TerminationStatement := by
  intro n d positive bound finite
  exact dvd_at_bounded_place 63 n d positive bound finite

theorem first : FirstStatement := by
  intro n d k positive bound withinLimit
  have hasStop : ∃ j : Nat, j = k ∨ d ∣ n * 10 ^ j := ⟨k, Or.inl rfl⟩
  let j := Nat.find hasStop
  have atTarget : j ≤ k := Nat.find_min' hasStop (Or.inl rfl)
  have atFinite (finite : Terminates n d) : j ≤ 63 :=
    Nat.find_min' hasStop (Or.inr (termination n d positive bound finite))
  have atLimit : j ≤ 117 := withinLimit.elim (fun targetBound => atTarget.trans targetBound) (fun finite =>
    (atFinite finite).trans (by decide))
  refine ⟨j, ⟨le_min atTarget atLimit, atFinite, Nat.find_spec hasStop, ?_⟩⟩
  intro i earlier divides
  exact Nat.find_min hasStop earlier (Or.inr divides)

end Feelite.AggregateDecimalExpansion
