import PowerPrefixMultiplySpec

namespace Feelite.PowerPrefixMultiplyChecks

open Aeneas Aeneas.Std Result
open PowerPrefixMultiplySpec

private def oneDigit (d : U8) : Digits := Slice.from [d] (by scalar_tac)

private theorem valid {d : U8} (h : 0 < d.val) (hd : d.val < 10) :
    Inputs (oneDigit d) (oneDigit d) (oneDigit 255#u8) := by
  have hp : Positive (oneDigit d) := by
    refine ⟨by change 0 < 1; decide, ?_, ?_⟩
    · intro i
      cases i with
      | zero => exact hd
      | succ i =>
        rw [digit, dite_eq_right (by change ¬ i + 1 < 1; omega)]
        decide
    · exact h
  exact ⟨hp, hp, by decide, by change 1 + 1 ≤ Usize.max; scalar_tac,
    by change 90 * min 1 1 ≤ U64.max; scalar_tac⟩

theorem rejects_constant (result : Result ((Usize × Bool) × Digits)) :
    ¬ Target (fun _ _ _ => result) := by
  intro h
  obtain ⟨n, l, xs, h₁, c₁⟩ := h _ _ _
    (valid (d := 1#u8) (by decide) (by decide))
  obtain ⟨m, flag, ys, h₂, c₂⟩ := h _ _ _
    (valid (d := 9#u8) (by decide) (by decide))
  cases Result.ok_injective (h₁.symm.trans h₂)
  have a := c₁.retained
  have b := c₂.retained
  have v1 : value (oneDigit 1#u8) = 1 := by decide +kernel
  have v9 : value (oneDigit 9#u8) = 9 := by decide +kernel
  have hn := c₁.count
  rw [v1, Nat.one_mul] at hn a
  rw [v9] at b
  have he : n.val = 1 := by
    by_contra hh
    have : 10 ^ 1 ≤ (10 : Nat) ^ (n.val - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [he] at a b
  have : (1 : Nat) = 81 := a.symm.trans b
  omega

end Feelite.PowerPrefixMultiplyChecks

#print axioms Feelite.PowerPrefixMultiplyChecks.rejects_constant
