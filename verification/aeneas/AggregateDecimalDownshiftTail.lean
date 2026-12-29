import AggregateDecimalDownshiftSpec

namespace Feelite.AggregateDecimalDownshift

open AggregateDecimalDownshiftSpec
open Aeneas Aeneas.Std

private theorem append_remainder {high low highBase lowBase : Nat}
    (highBound : high < highBase) (lowBound : low < lowBase) :
    high * lowBase + low < highBase * lowBase := by
  calc
    high * lowBase + low < high * lowBase + lowBase := Nat.add_lt_add_left lowBound _
    _ = (high + 1) * lowBase := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ highBase * lowBase := Nat.mul_le_mul_right _ highBound

private theorem append_sticky {high low lowBase : Nat} (basePos : 0 < lowBase) :
    (decide (low ≠ 0) || decide (high ≠ 0)) = decide (high * lowBase + low ≠ 0) := by
  by_cases highZero : high = 0 <;> by_cases lowZero : low = 0 <;>
    simp [highZero, lowZero, Nat.add_eq_zero_iff, Nat.ne_of_gt basePos]

theorem advance {n k q p digits next rest lower : Nat} {b : Bool}
    (h : Partial n k q p b) (len : p = digits + next) (keep : 2 ≤ next)
    (div : q = lower * 10 ^ digits + rest) (bound : rest < 10 ^ digits) :
    Partial n k lower next (b || decide (rest ≠ 0)) := by
  obtain ⟨_, removed, tail, total, _, decomp, tailBound, sticky⟩ := h
  refine ⟨by omega, removed + digits, rest * 10 ^ removed + tail, by omega,
    by omega, ?_, ?_, ?_⟩
  · rw [decomp, div, pow_add]
    ring
  · rw [pow_add, Nat.mul_comm (10 ^ removed)]
    exact append_remainder bound tailBound
  · rw [sticky]
    exact append_sticky (pow_pos (by decide) _)

theorem finish_digits {n k q p lower rest : Nat} {b : Bool}
    (h : Partial n k q p b) (div : q = lower * 10 ^ p + rest) (bound : rest < 10 ^ p) :
    Summary n k lower (rest / 10 ^ (p - 2) * (if p = 1 then 10 else 1))
      (b || decide (rest % 10 ^ (p - 2) ≠ 0)) := by
  obtain ⟨places, removed, tail, total, single, decomp, tailBound, sticky⟩ := h
  have power : 10 ^ k = 10 ^ removed * 10 ^ p := by rw [← total, pow_add]
  refine ⟨rest * 10 ^ removed + tail, ?_, ?_, ?_⟩
  · rw [decomp, div, power]
    ring
  · rw [power, Nat.mul_comm (10 ^ removed)]
    exact append_remainder bound tailBound
  · by_cases one : p = 1
    · subst p
      have empty := single rfl
      subst removed
      have tailZero : tail = 0 := by simpa using tailBound
      subst tail
      subst k
      refine ⟨0, ?_, by decide, ?_⟩
      · norm_num
        ring
      · simp [sticky, Nat.mod_one]
    · have splitPlaces : p - 2 + 2 = p := by omega
      have finalPower : 10 ^ k = 100 * (10 ^ (p - 2) * 10 ^ removed) := calc
        _ = 10 ^ removed * 10 ^ p := power
        _ = 10 ^ removed * (10 ^ (p - 2) * 10 ^ 2) := by
          rw [← pow_add (10 : Nat) (p - 2) 2, splitPlaces]
        _ = _ := by ring
      have splitPos : 0 < 10 ^ (p - 2) := pow_pos (by decide) _
      refine ⟨100 * (rest % 10 ^ (p - 2) * 10 ^ removed + tail), ?_, ?_, ?_⟩
      · simp only [ite_eq_right one, Nat.mul_one]
        rw [finalPower]
        calc
          100 * (rest * 10 ^ removed + tail) =
              100 * ((rest / 10 ^ (p - 2) * 10 ^ (p - 2) + rest % 10 ^ (p - 2)) *
                10 ^ removed + tail) :=
            congrArg (fun value => 100 * (value * 10 ^ removed + tail))
              (Nat.div_add_mod' rest (10 ^ (p - 2))).symm
          _ = _ := by ring
      · rw [finalPower]
        exact Nat.mul_lt_mul_of_pos_left
          (append_remainder (Nat.mod_lt rest splitPos) tailBound) (by decide)
      · simp only [sticky, ne_eq, Nat.mul_eq_zero, show (100 : Nat) ≠ 0 by decide, false_or]
        exact append_sticky (pow_pos (by decide) _)

theorem exhausted {n k p : Nat} {b : Bool} (h : Partial n k 0 p b) :
    Summary n k 0 0 b := by
  simpa using (finish_digits (lower := 0) (rest := 0) h (by simp) (pow_pos (by decide) _))

end Feelite.AggregateDecimalDownshift
