import LiteralCalls
import ArithmeticLiteral

namespace Feelite.ArithmeticLiteral

open Aeneas Aeneas.Std
open DecimalStorage
open PublicClassificationSpecIndependent (valueOf)
open NumberInputs (checked)

noncomputable section

abbrev Buffer := Array U8 38#usize

def savedDigits (digits : Buffer) (count : ℕ) : List ℕ :=
  (digits.val.take (min count 38)).map UScalar.val

def coefficient (items : List ℕ) := Nat.ofDigits 10 items.reverse

theorem appended (items : List ℕ) (d : ℕ) :
    coefficient (items ++ [d]) = d + 10 * coefficient items := by
  simp [coefficient, Nat.ofDigits_cons]

structure Captured (digits : Buffer) (count : ℕ) (excess : Bool) (m : ℕ) : Prop where
  upper : m < 10 ^ count
  lower : 0 < count → 10 ^ (count - 1) ≤ m
  valid : ∀ digit ∈ savedDigits digits count, digit < 10
  stored : excess = false → m = coefficient (savedDigits digits count) * 10 ^ (count - 38)
  lost : excess = true → ¬ 10 ^ (count - 38) ∣ m

variable {a : Buffer} {n m d : ℕ} {excess : Bool}

theorem initial (digits : Buffer) : Captured digits 0 false 0 := by
  constructor <;> simp [savedDigits, coefficient]

theorem Captured.digits (h : Captured a n excess m) (ok : n ≤ 38) :
    excess = false ∧ m = coefficient (savedDigits a n) := by
  have small : n - 38 = 0 := by omega
  have clear : excess = false := by
    by_contra bad
    exact h.lost (by cases excess <;> simp_all) (by simp [small])
  exact ⟨clear, by simpa [small] using h.stored clear⟩

private theorem bounds (h : Captured a n excess m) (hd : d < 10) (used : n ≠ 0 ∨ d ≠ 0) :
    d + 10 * m < 10 ^ (n + 1) ∧ 10 ^ n ≤ d + 10 * m := by
  have upper := h.upper
  constructor
  · rw [pow_succ]; omega
  · cases n with
    | zero => simp only [pow_zero]; omega
    | succ k =>
      have lower := h.lower (by omega)
      rw [Nat.succ_sub_one] at lower
      rw [pow_succ]; omega

theorem Captured.write (h : Captured a n excess m) (idx : Usize) (pos : idx.val = n)
    (space : n < 38) (byte : U8) (hd : byte.val < 10) (used : n ≠ 0 ∨ byte.val ≠ 0) :
    ∃ b, Array.update a idx byte = .ok b ∧ Captured b (n + 1) excess (byte.val + 10 * m) := by
  have size : a.val.length = 38 := Array.length_eq a
  obtain ⟨b, act, set⟩ := checked (Array.update_spec a idx byte (by change idx.val < a.val.length; omega))
  have changed : savedDigits b (n + 1) = savedDigits a n ++ [byte.val] := by
    unfold savedDigits
    rw [set, Array.set_val_eq, pos, min_eq_left (by omega : n + 1 ≤ 38), min_eq_left space.le,
        List.take_add_one, List.take_set_of_le le_rfl, List.getElem?_set_self (by omega)]
    simp
  obtain ⟨clear, same⟩ := h.digits space.le
  obtain ⟨upper, lower⟩ := bounds h hd used
  refine ⟨b, act, upper, fun _ => lower, ?_, ?_, ?_⟩
  · intro v mem
    rw [changed, List.mem_append, List.mem_singleton] at mem
    exact mem.elim (h.valid _) (fun eq => eq.symm ▸ hd)
  · intro _
    rw [changed, appended, ← same, show n + 1 - 38 = 0 by omega, pow_zero, mul_one]
  · simp [clear]

theorem Captured.beyond (h : Captured a n excess m) (full : 38 ≤ n) (hd : d < 10) :
    Captured a (n + 1) (excess || decide (d ≠ 0)) (d + 10 * m) := by
  have same : savedDigits a (n + 1) = savedDigits a n := by
    simp only [savedDigits, min_eq_right full, min_eq_right (show 38 ≤ n + 1 by omega)]
  have shift : n + 1 - 38 = n - 38 + 1 := by omega
  obtain ⟨upper, lower⟩ := bounds h hd (.inl (by omega))
  refine ⟨upper, fun _ => lower, same.symm ▸ h.valid, ?_, ?_⟩
  · intro clear
    obtain ⟨before, zero⟩ : excess = false ∧ d = 0 := by simpa using clear
    rw [zero, same, h.stored before, shift, pow_succ]
    ring
  · intro lost
    rintro ⟨q, multiple⟩
    rw [shift, pow_succ, mul_right_comm] at multiple
    have zero : d = 0 := by omega
    exact h.lost (by simpa [zero] using lost) ⟨q, by omega⟩

theorem Captured.outside (h : Captured a n excess m) (discarded : excess = true) (places : ℕ) :
    ¬ Fits 38 (valueOf m (-(places : ℤ))) := by
  have lost := h.lost discarded
  have full : 38 < n := by
    by_contra! small
    exact lost (by simp [Nat.sub_eq_zero_of_le small])
  rintro ⟨c, scale, size, _, eq⟩
  have ints : (m : ℤ) * 10 ^ scale = c * 10 ^ places := by
    unfold valueOf at eq
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, ← div_eq_mul_inv, ← div_eq_mul_inv] at eq
    have cross := (div_eq_div_iff (by positivity : (10 : ℚ) ^ places ≠ 0)
      (by positivity : (10 : ℚ) ^ scale ≠ 0)).mp eq
    exact_mod_cast cross
  have scaled : m * 10 ^ scale = c.natAbs * 10 ^ places := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs ints
  have widths : n - 1 + scale < 38 + places := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp
    rw [pow_add, pow_add]
    calc
      _ ≤ m * 10 ^ scale := Nat.mul_le_mul_right _ (h.lower (by omega))
      _ = _ := scaled
      _ < _ := Nat.mul_lt_mul_of_pos_right size (by positivity)
  have recover : m = c.natAbs * 10 ^ (places - scale) := by
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 10 ^ scale)
    rw [scaled, mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  exact lost (recover.symm ▸ dvd_mul_of_dvd_right (Nat.pow_dvd_pow 10 (by omega)) c.natAbs)

end
end Feelite.ArithmeticLiteral
