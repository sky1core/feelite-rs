import SquareRootMidpointSpec
import Mathlib.Tactic.Ring

namespace Feelite.SquareRootMidpoint

open SquareRootMidpointSpec
open feelite_decnum

private theorem scaledSquareLt {d a b : Nat} (positive : 0 < d) (less : a < b) :
    d * a ^ 2 < d * b ^ 2 :=
  Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left less (by decide)) positive

private theorem doubledBracket {n d x : Nat} (bracket : Bracket n d x) :
    0 < d ∧ d * (2 * x) ^ 2 ≤ 4 * n ∧ 4 * n < d * (2 * x + 2) ^ 2 := by
  obtain ⟨lower, upper⟩ := bracket
  have positive : 0 < d := by
    by_contra h
    have zero : d = 0 := by omega
    simp [zero] at upper
  refine ⟨positive, ?_, ?_⟩
  · calc
      d * (2 * x) ^ 2 = 4 * (d * x ^ 2) := by ring
      _ ≤ 4 * n := Nat.mul_le_mul_left 4 lower
  · calc
      4 * n < 4 * (d * (x + 1) ^ 2) := Nat.mul_lt_mul_of_pos_left upper (by decide)
      _ = d * (2 * x + 2) ^ 2 := by ring

private theorem nearestLower {n d x : Nat} (positive : 0 < d)
    (lower : d * (2 * x) ^ 2 ≤ 4 * n) (mid : 4 * n ≤ d * (2 * x + 1) ^ 2)
    (even : 4 * n = d * (2 * x + 1) ^ 2 → x % 2 = 0) : Nearest n d x := by
  have lowerStrict (hx : 0 < x) : d * (2 * x - 1) ^ 2 < 4 * n :=
    (scaledSquareLt positive (show 2 * x - 1 < 2 * x by omega)).trans_le lower
  refine ⟨mid, fun hx => (lowerStrict hx).le, ?_⟩
  rintro (tie | ⟨hx, tie⟩)
  · exact even tie
  · exact ((lowerStrict hx).ne tie).elim

private theorem nearestUpper {n d x : Nat} (positive : 0 < d)
    (upper : 4 * n < d * (2 * x + 2) ^ 2) (mid : d * (2 * x + 1) ^ 2 ≤ 4 * n)
    (even : d * (2 * x + 1) ^ 2 = 4 * n → (x + 1) % 2 = 0) :
    Nearest n d (x + 1) := by
  have upperStrict : 4 * n < d * (2 * (x + 1) + 1) ^ 2 :=
    upper.trans (scaledSquareLt positive (by omega))
  have lowerIndex : 2 * (x + 1) - 1 = 2 * x + 1 := by omega
  refine ⟨upperStrict.le, ?_, ?_⟩
  · intro _
    simpa only [lowerIndex] using mid
  · rintro (tie | ⟨_, tie⟩)
    · exact (upperStrict.ne tie).elim
    · exact even (by simpa only [lowerIndex] using tie)

theorem choice : ChoiceStatement := by
  constructor
  · intro n d q bracket exactRoot
    obtain ⟨positive, lower, _⟩ := doubledBracket bracket
    have mid : 4 * n < d * (2 * q + 1) ^ 2 := by
      calc
        4 * n = d * (2 * q) ^ 2 := by rw [exactRoot]; ring
        _ < d * (2 * q + 1) ^ 2 := scaledSquareLt positive (by omega)
    exact nearestLower positive lower mid.le (fun tie => (mid.ne tie).elim)
  · intro n d x side bracket hside
    obtain ⟨positive, lower, upper⟩ := doubledBracket bracket
    rcases lt_trichotomy (4 * n) (d * (2 * x + 1) ^ 2) with below | tie | above
    · rw [hside, Nat.compare_eq_lt.mpr below]
      refine ⟨false, ?_, ?_⟩
      · simp [Decision, round.half_even_increment]
      · change Nearest n d x
        exact nearestLower positive lower below.le (fun h => (below.ne h).elim)
    · rw [hside, Nat.compare_eq_eq.mpr tie]
      by_cases odd : x % 2 = 1
      · refine ⟨true, ?_, ?_⟩
        · simp [Decision, round.half_even_increment, odd]
        · change Nearest n d (x + 1)
          exact nearestUpper positive upper tie.symm.le (fun _ => by omega)
      · refine ⟨false, ?_, ?_⟩
        · simp [Decision, round.half_even_increment, odd]
        · change Nearest n d x
          exact nearestLower positive lower tie.le (fun _ => by omega)
    · rw [hside, Nat.compare_eq_gt.mpr above]
      refine ⟨true, ?_, ?_⟩
      · simp [Decision, round.half_even_increment]
      · change Nearest n d (x + 1)
        exact nearestUpper positive upper above.le (fun h => (above.ne h).elim)

end Feelite.SquareRootMidpoint
