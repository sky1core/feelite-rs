import RestoringSquareRootSpec

namespace Feelite.RestoringSquareRoot

open DivisionCorePremises (radix wordsValue wordsValue_lt)
open RestoringSquareRootSpec

theorem space_for_trial {width work q r p : Nat}
    (hw : width < work) (hq : q < radix ^ width) (hr : r ≤ 2 * q) (hp : p < 4) :
    q * 4 + 1 < radix ^ work ∧ r * 4 + p < radix ^ work := by
  have space : radix ^ width * 18446744073709551616 ≤ radix ^ work := by
    change radix ^ width * radix ≤ radix ^ work
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hw
  omega

theorem next_digit {n i q r p : Nat}
    (he : n / 4 ^ (i + 1) = q ^ 2 + r) (hp : p = n / 4 ^ i % 4) :
    n / 4 ^ i = (2 * q) ^ 2 + (r * 4 + p) := by
  have h := Nat.mod_add_div (n / 4 ^ i) 4
  rw [Nat.div_div_eq_div_mul, ← pow_succ, he, ← hp] at h
  calc
    _ = p + 4 * (q ^ 2 + r) := h.symm
    _ = _ := by ring

theorem restore_step {n q r p q' r' : Nat} (bit : Bool)
    (hr : r ≤ 2 * q) (hp : p < 4) (he : n = (2 * q) ^ 2 + (r * 4 + p))
    (hq' : q' = q * 2 + (if bit then 1 else 0))
    (hc : bit = true ↔ q * 4 + 1 ≤ r * 4 + p)
    (hrem : r' + (if bit then q * 4 + 1 else 0) = r * 4 + p) :
    n = q' ^ 2 + r' ∧ r' ≤ 2 * q' := by
  cases bit <;> simp only [Bool.false_eq_true, false_iff, true_iff, ↓reduceIte] at *
  · constructor
    · rw [hq', he, ← hrem]
      ring
    · omega
  · constructor
    · rw [hq', he, ← hrem]
      ring
    · omega

theorem root_fits (input : Words) {width i q r : Nat}
    (hw : input.val.length ≤ 2 * width)
    (he : wordsValue input.val / 4 ^ i = q ^ 2 + r) :
    q < radix ^ width := by
  have hcap := (wordsValue_lt input.val).trans_le (Nat.pow_le_pow_right (by decide) hw)
  rw [Nat.mul_comm 2 width, pow_mul] at hcap
  by_contra! h
  have ht := Nat.pow_le_pow_left h 2
  have hdiv := Nat.div_le_self (wordsValue input.val) (4 ^ i)
  omega

end Feelite.RestoringSquareRoot
