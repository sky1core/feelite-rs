import RoundedPowerSpec

/-!
Values of decimal endpoints: a natural coefficient times a power of ten.
-/

namespace Feelite.RoundedPowerArithmetic

/-- The value of an endpoint with coefficient `c` and decimal exponent `x`. -/
def endpointValue (c : ℕ) (x : ℤ) : ℚ := (c : ℚ) * (10 : ℚ) ^ x

theorem endpointValue_pos {c : ℕ} (h : 0 < c) (x : ℤ) : 0 < endpointValue c x := by
  unfold endpointValue
  have hc : (0 : ℚ) < c := by exact_mod_cast h
  exact mul_pos hc (zpow_pos (by norm_num) x)

theorem endpointValue_mul (c₁ c₂ : ℕ) (x₁ x₂ : ℤ) :
    endpointValue c₁ x₁ * endpointValue c₂ x₂ = endpointValue (c₁ * c₂) (x₁ + x₂) := by
  unfold endpointValue
  rw [zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0)]
  push_cast
  ring

theorem endpointValue_shift (c d : ℕ) (x : ℤ) :
    endpointValue c (x + d) = endpointValue (c * 10 ^ d) x := by
  unfold endpointValue
  rw [zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0), zpow_natCast]
  push_cast
  ring

theorem endpointValue_le {a b : ℕ} (h : a ≤ b) (x : ℤ) : endpointValue a x ≤ endpointValue b x := by
  unfold endpointValue
  have : (a : ℚ) ≤ b := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_right this (zpow_pos (by norm_num) x).le

/-- A coefficient that carries out of its width denotes the same value one exponent higher. -/
theorem carry_value (c len : ℕ) (x : ℤ) (hlen : 0 < len) (h : c + 1 = 10 ^ len) :
    endpointValue (10 ^ (len - 1)) (x + 1) = endpointValue (c + 1) x := by
  have := endpointValue_shift (10 ^ (len - 1)) 1 x
  rw [Nat.cast_one] at this
  rw [this, h, ← pow_add, Nat.sub_add_cancel hlen]

end Feelite.RoundedPowerArithmetic
