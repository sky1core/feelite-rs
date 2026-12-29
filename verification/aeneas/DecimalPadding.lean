import Aeneas

namespace Feelite.DecimalPadding

open Aeneas Aeneas.Std

abbrev RemoveFn := Array U64 4#usize → U64 → Result (Array U64 4#usize × U32)

/-- `f a limit` returns `a` without its trailing decimal zeros, at most `limit` of them, and the
number of removed zeros. Zero has no zeros to remove. -/
def RemovesZeros (value : Array U64 4#usize → Nat) (f : RemoveFn) : Prop :=
  ∀ a limit, ∃ reduced removed, f a limit = .ok (reduced, removed) ∧
    removed.val ≤ limit.val ∧ removed.val ≤ 77 ∧
    value a = value reduced * 10 ^ removed.val ∧
    (value a = 0 → removed.val = 0) ∧
    (value a ≠ 0 → removed.val < limit.val → value reduced % 10 ≠ 0)

section Model

variable (value : Array U64 4#usize → Nat) (encode : Nat → Array U64 4#usize)

private noncomputable def zeros (n limit : Nat) : Nat := by
  classical
  exact if n = 0 then 0 else Nat.findGreatest (fun k => 10 ^ k ∣ n) (min limit 77)

private theorem zeros_le (n limit : Nat) : zeros n limit ≤ min limit 77 := by
  unfold zeros
  split
  · exact Nat.zero_le _
  · exact Nat.findGreatest_le _

noncomputable def model : RemoveFn := fun a limit =>
  let count := zeros (value a) limit.val
  .ok (encode (value a / 10 ^ count),
    U32.ofNatCore count (by
      have := (zeros_le (value a) limit.val).trans (min_le_right ..)
      change count < 4294967296
      omega))

theorem model_removesZeros (fits : ∀ a, value a < 2 ^ 256)
    (encoded : ∀ n, n < 2 ^ 256 → value (encode n) = n) :
    RemovesZeros value (model value encode) := by
  classical
  intro a limit
  have bound := zeros_le (value a) limit.val
  have divides : 10 ^ zeros (value a) limit.val ∣ value a := by
    unfold zeros
    split
    · simp
    · exact Nat.findGreatest_spec (P := fun k => 10 ^ k ∣ value a) (Nat.zero_le _) (by simp)
  have reduced : value (encode (value a / 10 ^ zeros (value a) limit.val)) =
      value a / 10 ^ zeros (value a) limit.val :=
    encoded _ ((Nat.div_le_self ..).trans_lt (fits a))
  refine ⟨_, _, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [U32.ofNatCore_val_eq, reduced]
  · exact bound.trans (min_le_left ..)
  · exact bound.trans (min_le_right ..)
  · exact (Nat.div_mul_cancel divides).symm
  · intro zero
    simp [zeros, zero]
  · intro nonzero below ends
    have more : 10 ^ (zeros (value a) limit.val + 1) ∣ value a := by
      rw [pow_succ]
      exact Nat.mul_dvd_of_dvd_div divides (Nat.dvd_of_mod_eq_zero ends)
    by_cases inside : zeros (value a) limit.val + 1 ≤ min limit.val 77
    · have greatest := Nat.le_findGreatest (P := fun k => 10 ^ k ∣ value a) inside more
      have same : zeros (value a) limit.val =
          Nat.findGreatest (fun k => 10 ^ k ∣ value a) (min limit.val 77) := by
        simp [zeros, nonzero]
      omega
    · have last : zeros (value a) limit.val = 77 := by omega
      rw [last] at more
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) more
      have := fits a
      norm_num at *
      omega

end Model

#print axioms model_removesZeros

end Feelite.DecimalPadding
