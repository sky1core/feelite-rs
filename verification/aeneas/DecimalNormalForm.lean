import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Feelite.PublicClassificationSpecIndependent

theorem ten_zpow_ne (t : ℤ) : (10 : ℚ) ^ t ≠ 0 := zpow_ne_zero _ (by norm_num)

theorem normalForm_unique_le {m m' t t' : ℤ} (hle : t ≤ t') (hm : ¬ (10 : ℤ) ∣ m) (heq : (m : ℚ) * 10 ^ t = (m' : ℚ) * 10 ^ t') : m = m' ∧ t = t' := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
  have ht' : t' = t + n := by omega
  rw [ht', zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0), zpow_natCast] at heq
  have hq : (m : ℚ) = (m' : ℚ) * 10 ^ n := by
    have := mul_right_cancel₀ (ten_zpow_ne t) (by rw [heq]; ring : (m : ℚ) * 10 ^ t = ((m' : ℚ) * 10 ^ n) * 10 ^ t)
    exact this
  have hz : m = m' * 10 ^ n := by exact_mod_cast hq
  cases n with
  | zero => simp at hz; exact ⟨hz, by omega⟩
  | succ k =>
    exfalso; apply hm
    exact ⟨m' * 10 ^ k, by rw [hz, pow_succ]; ring⟩

end Feelite.PublicClassificationSpecIndependent
