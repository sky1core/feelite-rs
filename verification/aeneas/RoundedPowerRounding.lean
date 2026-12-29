import RoundedPowerArithmetic

/-!
The magnitude threshold of an endpoint, and half-even rounding decided from discarded digits
and from a division remainder.
-/

namespace Feelite.RoundedPowerRounding

open Feelite.DivisionSpec (roundHalfEven)
open Feelite.RoundedPowerArithmetic

/-- An endpoint of `len` digits reaches `10^38` exactly when its exponent plus `len` exceeds 38. -/
theorem large_iff (c len : ℕ) (x : ℤ) (hlen : 0 < len) (hlow : 10 ^ (len - 1) ≤ c)
    (hhigh : c < 10 ^ len) : (10 : ℚ) ^ 38 ≤ endpointValue c x ↔ 38 < x + len := by
  have ten : (1 : ℚ) ≤ 10 := by norm_num
  have ne : (10 : ℚ) ≠ 0 := by norm_num
  have lowq : ((10 : ℚ) ^ (len - 1 : ℕ)) ≤ (c : ℚ) := by exact_mod_cast hlow
  have highq : (c : ℚ) < ((10 : ℚ) ^ (len : ℕ)) := by exact_mod_cast hhigh
  have xpos : (0 : ℚ) < (10 : ℚ) ^ x := zpow_pos (by norm_num) x
  unfold endpointValue
  constructor
  · intro h
    by_contra hn
    have hle : x + len ≤ 38 := by omega
    have : (c : ℚ) * (10 : ℚ) ^ x < (10 : ℚ) ^ (38 : ℤ) := by
      calc (c : ℚ) * (10 : ℚ) ^ x < (10 : ℚ) ^ (len : ℕ) * (10 : ℚ) ^ x :=
            mul_lt_mul_of_pos_right highq xpos
        _ = (10 : ℚ) ^ ((len : ℤ) + x) := by rw [zpow_add₀ ne, zpow_natCast]
        _ ≤ (10 : ℚ) ^ (38 : ℤ) := zpow_le_zpow_right₀ ten (by omega)
    have e : (10 : ℚ) ^ (38 : ℤ) = (10 : ℚ) ^ (38 : ℕ) := by norm_cast
    rw [e] at this
    exact absurd h (not_le.mpr this)
  · intro h
    calc (10 : ℚ) ^ (38 : ℕ) = (10 : ℚ) ^ (38 : ℤ) := by norm_cast
      _ ≤ (10 : ℚ) ^ (((len - 1 : ℕ) : ℤ) + x) := zpow_le_zpow_right₀ ten (by omega)
      _ = (10 : ℚ) ^ (len - 1 : ℕ) * (10 : ℚ) ^ x := by rw [zpow_add₀ ne, zpow_natCast]
      _ ≤ (c : ℚ) * (10 : ℚ) ^ x := mul_le_mul_of_nonneg_right lowq xpos.le

/-- Half-even rounding of `p + r/d` from the comparison of `2r` with `d` and the parity of `p`. -/
theorem half_even_units (p r d : ℕ) (hd : 0 < d) (hr : r < d) :
    roundHalfEven ((p : ℚ) + (r : ℚ) / (d : ℚ)) =
      if d < 2 * r ∨ (2 * r = d ∧ p % 2 = 1) then (p : ℤ) + 1 else (p : ℤ) := by
  have hdp : (0 : ℚ) < d := by exact_mod_cast hd
  have hrq : (r : ℚ) < d := by exact_mod_cast hr
  have hfloor : ((p : ℚ) + (r : ℚ) / (d : ℚ)).floor = (p : ℤ) := by
    rw [show ((p : ℚ) + (r : ℚ) / (d : ℚ)).floor = ⌊(p : ℚ) + (r : ℚ) / (d : ℚ)⌋ from rfl,
      Int.floor_eq_iff]
    constructor
    · push_cast
      have : (0 : ℚ) ≤ (r : ℚ) / d := by positivity
      linarith
    · push_cast
      have : (r : ℚ) / d < 1 := (div_lt_one hdp).mpr hrq
      linarith
  have hpart : (p : ℚ) + (r : ℚ) / (d : ℚ) - ((p : ℤ) : ℚ) = (r : ℚ) / (d : ℚ) := by
    push_cast
    ring
  have below : (r : ℚ) / (d : ℚ) < 1 / 2 ↔ 2 * r < d := by
    rw [div_lt_iff₀ hdp]
    constructor
    · intro h
      exact_mod_cast (show (2 : ℚ) * (r : ℚ) < (d : ℚ) by linarith)
    · intro h
      have h' : (2 : ℚ) * (r : ℚ) < (d : ℚ) := by exact_mod_cast h
      linarith
  have exactHalf : (r : ℚ) / (d : ℚ) = 1 / 2 ↔ 2 * r = d := by
    rw [div_eq_iff hdp.ne']
    constructor
    · intro h
      exact_mod_cast (show (2 : ℚ) * (r : ℚ) = (d : ℚ) by linarith)
    · intro h
      have h' : (2 : ℚ) * (r : ℚ) = (d : ℚ) := by exact_mod_cast h
      linarith
  have parity : (p : ℤ) % 2 = 0 ↔ p % 2 = 0 := by omega
  unfold roundHalfEven
  dsimp only
  rw [hfloor, hpart]
  simp only [below, exactHalf, parity]
  split_ifs with h1 h2 h2 <;> first | rfl | omega

/-- A nonnegative value below one half rounds to zero. -/
theorem half_even_small {y : ℚ} (h0 : 0 ≤ y) (h : y < 1 / 2) : roundHalfEven y = 0 := by
  have hfloor : y.floor = 0 := by
    rw [show y.floor = ⌊y⌋ from rfl, Int.floor_eq_iff]
    constructor
    · simpa using h0
    · push_cast
      linarith
  unfold roundHalfEven
  dsimp only
  rw [hfloor]
  simp only [Int.cast_zero, sub_zero]
  rw [ite_eq_left (Or.inl h)]

/-- Half-even rounding of a quotient of naturals from its integer quotient and remainder. -/
theorem half_even_quotient (n c : ℕ) (hc : 0 < c) :
    roundHalfEven ((n : ℚ) / (c : ℚ)) =
      if c < 2 * (n % c) ∨ (2 * (n % c) = c ∧ n / c % 2 = 1) then ((n / c : ℕ) : ℤ) + 1
      else ((n / c : ℕ) : ℤ) := by
  have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have split : (n : ℚ) / (c : ℚ) = ((n / c : ℕ) : ℚ) + ((n % c : ℕ) : ℚ) / (c : ℚ) := by
    have := Nat.div_add_mod n c
    have e : (n : ℚ) = (c : ℚ) * ((n / c : ℕ) : ℚ) + ((n % c : ℕ) : ℚ) := by exact_mod_cast this.symm
    rw [e]
    field_simp
  rw [split]
  exact half_even_units (n / c) (n % c) c hc (Nat.mod_lt _ hc)

/-- Half-even rounding after `k` discarded digits, decided by the leading discarded digit,
whether a lower discarded digit is nonzero, and the parity of the kept coefficient. -/
theorem half_even_discard (c k : ℕ) (hk : 0 < k) :
    roundHalfEven ((c : ℚ) / ((10 ^ k : ℕ) : ℚ)) =
      if 5 < c / 10 ^ (k - 1) % 10 ∨
          (c / 10 ^ (k - 1) % 10 = 5 ∧ (c % 10 ^ (k - 1) ≠ 0 ∨ c / 10 ^ k % 2 = 1))
      then ((c / 10 ^ k : ℕ) : ℤ) + 1 else ((c / 10 ^ k : ℕ) : ℤ) := by
  rw [half_even_quotient c (10 ^ k) (by positivity)]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hm : 0 < 10 ^ j := by positivity
  have hrem : c % 10 ^ (j + 1) = c % 10 ^ j + 10 ^ j * (c / 10 ^ j % 10) := by
    rw [pow_succ, Nat.mod_mul]
  have hlow : c % 10 ^ j < 10 ^ j := Nat.mod_lt _ hm
  have hhalf : c / 10 ^ j % 10 < 10 := Nat.mod_lt _ (by norm_num)
  have hd : 10 ^ (j + 1) = 10 * 10 ^ j := by rw [pow_succ, Nat.mul_comm]
  rw [hrem, hd]
  generalize c / (10 * 10 ^ j) % 2 = parity
  generalize c % 10 ^ j = low at hlow
  generalize c / 10 ^ j % 10 = half at hhalf
  generalize 10 ^ j = m at hm hlow
  have cond : (10 * m < 2 * (low + m * half) ∨ (2 * (low + m * half) = 10 * m ∧ parity = 1)) ↔
      (5 < half ∨ (half = 5 ∧ (low ≠ 0 ∨ parity = 1))) := by
    interval_cases half <;> omega
  simp only [cond]

end Feelite.RoundedPowerRounding
