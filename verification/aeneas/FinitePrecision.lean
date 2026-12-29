import BoundarySpec
import DecimalStorage

namespace Feelite.FinitePrecision

open BoundarySpec DecimalStorage

private theorem factor_size {b m : ℤ} {n : ℕ} (nz : b ≠ 0) (reduced : ¬ (10 : ℤ) ∣ m)
    (divides : (10 : ℤ) ^ n ∣ b * m) : 2 ^ n ≤ b.natAbs := by
  have power (p : ℤ) (prime : Prime p) (low : 2 ≤ p.natAbs) (factor : p ∣ 10)
      (no : ¬ p ∣ m) : 2 ^ n ≤ b.natAbs := by
    have dvd := prime.pow_dvd_of_dvd_mul_right n no ((pow_dvd_pow_of_dvd factor n).trans divides)
    have size := Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (Int.natAbs_dvd_natAbs.mpr dvd)
    rw [Int.natAbs_pow] at size
    exact (Nat.pow_le_pow_left low n).trans size
  rcases (by omega : ¬ (2 : ℤ) ∣ m ∨ ¬ (5 : ℤ) ∣ m) with h | h
  · exact power 2 Int.prime_two (by decide) (by decide) h
  · exact power 5 (Int.prime_iff_natAbs_prime.mpr Nat.prime_five) (by decide) (by decide) h

theorem shorten {a b : ℤ} {k : ℕ} (nz : b ≠ 0) (small : b.natAbs < 2 ^ (k + 1))
    (finite : ∃ n : ℕ, b ∣ a * 10 ^ n) : b ∣ a * 10 ^ k := by
  let n := Nat.find finite
  have dvd : b ∣ a * 10 ^ n := Nat.find_spec finite
  by_cases enough : n ≤ k
  · exact dvd.trans (mul_dvd_mul_left a (pow_dvd_pow 10 enough))
  obtain ⟨m, equation⟩ := dvd
  have reduced : ¬ (10 : ℤ) ∣ m := by
    rintro ⟨r, hr⟩
    apply Nat.find_min finite (show n - 1 < n by omega)
    refine ⟨r, mul_right_cancel₀ (by decide : (10 : ℤ) ≠ 0) ?_⟩
    rw [mul_assoc a, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n), equation, hr]
    ring
  have big := factor_size nz reduced (show (10 : ℤ) ^ n ∣ b * m by
    rw [← equation]; exact dvd_mul_left _ _)
  exact False.elim (small.not_ge ((Nat.pow_le_pow_right (by decide) (by omega : k + 1 ≤ n)).trans big))

private theorem finite_fraction {a b : ℤ} {u v : ℕ}
    (nz : (b : ℚ) * 10 ^ (-(v : ℤ)) ≠ 0)
    (finite : Terminating ((a * 10 ^ (-(u : ℤ)) : ℚ) / (b * 10 ^ (-(v : ℤ))))) :
    ∃ n : ℕ, b ∣ a * 10 ^ n := by
  obtain ⟨c, p, eq⟩ := finite
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (a * 10 ^ (-(u : ℤ)) : ℚ) / (b * 10 ^ (-(v : ℤ))) =
      (m : ℚ) * 10 ^ p := by
    have nonnegative : (0 : ℚ) ≤ c * 10 ^ p :=
      mul_nonneg (Nat.cast_nonneg c) (zpow_nonneg (by norm_num) _)
    rcases (abs_eq nonnegative).mp eq with h | h
    · exact ⟨c, by simpa using h⟩
    · exact ⟨-(c : ℤ), by simpa using h⟩
  rw [div_eq_iff nz] at hm
  let t : ℤ := p + u - v
  have ten : (10 : ℚ) ≠ 0 := by decide
  have base : (a : ℚ) = (b : ℚ) * m * 10 ^ t := by
    calc
      _ = (a : ℚ) * 10 ^ (-(u : ℤ)) * 10 ^ (u : ℤ) := by
        rw [mul_assoc, ← zpow_add₀ ten, neg_add_cancel, zpow_zero, mul_one]
      _ = _ := by rw [hm, show t = p + u + -(v : ℤ) by rfl, zpow_add₀ ten, zpow_add₀ ten]; ring
  let n := (-t).toNat
  let k := t.toNat
  refine ⟨n, m * 10 ^ k, ?_⟩
  have h : (a : ℚ) * 10 ^ n = (b : ℚ) * (m * 10 ^ k) := by
    rw [base, mul_assoc ((b : ℚ) * m), ← zpow_natCast, ← zpow_add₀ ten,
      show t + (n : ℤ) = k by unfold n k; omega, zpow_natCast, mul_assoc]
  exact_mod_cast h

theorem bounded {d e : ℕ} (digits : d ≤ 76) (safe : 10 ^ e ≤ 2 ^ (77 - d))
    {x y : ℚ} (hx : Fits d x) (hy : Fits e y) (nz : y ≠ 0) (finite : Terminating (x / y)) :
    Fits 76 (x / y) := by
  obtain ⟨a, u, ha, hu, rfl⟩ := hx
  obtain ⟨b, v, hb, hv, rfl⟩ := hy
  let k := 76 - d
  have le : e ≤ k := by
    by_contra! top
    have gt := Nat.pow_lt_pow_left (by decide : 2 < 10) (show 77 - d ≠ 0 by omega)
    exact gt.not_ge ((Nat.pow_le_pow_right (by decide) (show 77 - d ≤ e by unfold k at top; omega)).trans safe)
  have ne : b ≠ 0 := by intro eq; subst b; simp at nz
  have small : b.natAbs < 2 ^ (k + 1) := by
    rw [show k + 1 = 77 - d by unfold k; omega]
    exact hb.trans_le safe
  obtain ⟨m, eq⟩ := shorten ne small (finite_fraction nz finite)
  refine ⟨m, u + k - v, ?_, by unfold k; omega, ?_⟩
  · calc
      m.natAbs ≤ b.natAbs * m.natAbs := Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr ne)
      _ = a.natAbs * 10 ^ k := by rw [← Int.natAbs_mul, ← eq, Int.natAbs_mul, Int.natAbs_pow]; rfl
      _ < 10 ^ d * 10 ^ k := Nat.mul_lt_mul_of_pos_right ha (by positivity)
      _ = 10 ^ 76 := by rw [← pow_add, Nat.add_sub_of_le digits]
  · have ten : (10 : ℚ) ≠ 0 := by decide
    rw [div_eq_iff nz, mul_mul_mul_comm (m : ℚ) _ (b : ℚ), mul_comm (m : ℚ),
      ← Int.cast_mul, ← eq, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ← zpow_natCast,
      mul_assoc (a : ℚ), ← zpow_add₀ ten, ← zpow_add₀ ten]
    congr 2
    omega

theorem power_of_two {d e : ℕ} (pos : 1 ≤ d) (digits : d ≤ 76) (large : 2 ^ (77 - d) < 10 ^ e) :
    let k := 77 - d
    let x := (10 : ℚ) ^ (-(d : ℤ))
    let y := (2 : ℚ) ^ k
    let q := (5 : ℚ) ^ k * 10 ^ (-77 : ℤ)
    Fits d x ∧ Fits e y ∧ y ≠ 0 ∧ x / y = q ∧ Terminating q ∧ Storable q ∧ ¬ Fits 76 q := by
  intro k x y q
  have small : (5 ^ k : ℤ).natAbs < 2 ^ 256 := by
    rw [Int.natAbs_pow]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < (5 : ℤ).natAbs)
      (show k ≤ 76 by unfold k; omega)) (by decide)
  have last : ¬ (10 : ℤ) ∣ 5 ^ k := by
    intro h
    exact (by decide : ¬ (2 : ℤ) ∣ 5)
      (Int.prime_two.dvd_of_dvd_pow ((by decide : (2 : ℤ) ∣ 10).trans h))
  refine ⟨⟨1, d, ?_, le_rfl, by simp [x]⟩, ⟨2 ^ k, 0, ?_, Nat.zero_le _, by simp [y]⟩,
    by unfold y; positivity, ?_, ⟨5 ^ k, -77, ?_⟩, ⟨5 ^ k, -77, small, by decide, by decide, ?_⟩, ?_⟩
  · exact lt_of_lt_of_le (by decide : (1 : ℤ).natAbs < 10 ^ 1) (Nat.pow_le_pow_right (by decide) pos)
  · rw [Int.natAbs_pow]
    exact large
  · have together : (10 : ℚ) ^ 77 = 10 ^ d * (2 ^ k * 5 ^ k) := by
      rw [← mul_pow, show (2 : ℚ) * 5 = 10 by norm_num, ← pow_add, show d + k = 77 by unfold k; omega]
    change (10 : ℚ) ^ (-(d : ℤ)) / 2 ^ k = 5 ^ k * 10 ^ (-77 : ℤ)
    rw [zpow_neg, zpow_natCast, zpow_neg, show (77 : ℤ) = ((77 : ℕ) : ℤ) by rfl,
      zpow_natCast, together]
    field_simp
  · unfold q
    rw [abs_of_pos (by positivity), Nat.cast_pow, Nat.cast_ofNat]
  · simp [q]
  · have eq : q = ((5 ^ k : ℤ) : ℚ) * 10 ^ (-77 : ℤ) := by simp [q]
    rw [eq, normalized last]
    exact fun h => (by decide : ¬ -(76 : ℤ) ≤ -77) h.2.1

end Feelite.FinitePrecision

#print axioms Feelite.FinitePrecision.shorten
#print axioms Feelite.FinitePrecision.bounded
#print axioms Feelite.FinitePrecision.power_of_two
