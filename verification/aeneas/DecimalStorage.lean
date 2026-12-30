import DecimalNormalForm
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Positivity

namespace Feelite.DecimalStorage

def Fits (digits : ℕ) (q : ℚ) : Prop :=
  ∃ (c : ℤ) (s : ℕ), c.natAbs < 10 ^ digits ∧ s ≤ digits ∧
    q = (c : ℚ) * 10 ^ (-(s : ℤ))

theorem zero (digits : ℕ) : Fits digits 0 :=
  ⟨0, 0, Nat.pow_pos (by decide), Nat.zero_le _, by simp⟩

theorem neg {digits : ℕ} {q : ℚ} (h : Fits digits q) : Fits digits (-q) := by
  obtain ⟨c, s, hc, hs, rfl⟩ := h
  exact ⟨-c, s, by simpa using hc, hs, by simp⟩

theorem grid {digits : ℕ} {x : ℚ} (hx : Fits digits x) :
    ∃ k : ℤ, x * 10 ^ digits = k := by
  obtain ⟨c, s, _, hs, rfl⟩ := hx
  refine ⟨c * 10 ^ (digits - s), ?_⟩
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_assoc, zpow_neg, zpow_natCast]
  congr 1
  conv => lhs; rhs; rw [← Nat.add_sub_of_le hs, pow_add]
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

theorem magnitude_le {digits : ℕ} {q : ℚ} (fits : Fits digits q) :
    |q| ≤ (10 : ℚ) ^ digits - 1 := by
  obtain ⟨m, s, small, _, rfl⟩ := fits
  rw [abs_mul, zpow_neg, zpow_natCast, abs_of_pos (by positivity : (0 : ℚ) < (10 ^ s : ℚ)⁻¹)]
  apply le_trans (mul_le_of_le_one_right (abs_nonneg _) (inv_le_one_of_one_le₀
    (one_le_pow₀ (by norm_num))))
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, le_sub_iff_add_le]
  exact_mod_cast small

theorem magnitude_lt {digits : ℕ} {q : ℚ} (h : Fits digits q) : |q| < 10 ^ digits :=
  (magnitude_le h).trans_lt (sub_lt_self _ (by norm_num))

theorem exponent_lt {digits : ℕ} {m t : ℤ} (hm : m ≠ 0) (h : Fits digits ((m : ℚ) * 10 ^ t)) :
    t < (digits : ℤ) := by
  by_contra! ge
  have mag := magnitude_lt h
  rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℚ) < 10) t)] at mag
  have one : (1 : ℚ) ≤ |(m : ℚ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |m| from Int.add_one_le_iff.mpr (abs_pos.mpr hm))
  have lower : (10 : ℚ) ^ digits ≤ 10 ^ t := by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) ge
  have pos := zpow_pos (by norm_num : (0 : ℚ) < 10) t
  exact mag.not_ge (lower.trans (le_mul_of_one_le_left pos.le one))

theorem normalized {m t : ℤ} (hm : ¬ (10 : ℤ) ∣ m) (digits : ℕ) :
    Fits digits ((m : ℚ) * 10 ^ t) ↔
      m.natAbs < 10 ^ digits ∧ -(digits : ℤ) ≤ t ∧ |(m : ℚ) * 10 ^ t| < 10 ^ digits := by
  constructor
  · rintro ⟨c, s, hc, hs, eq⟩
    have le : -(s : ℤ) ≤ t := by
      by_contra! h
      exact h.ne (PublicClassificationSpecIndependent.normalForm_unique_le h.le hm eq).2
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr le)
    have shift : t = -(s : ℤ) + n := by omega
    have coeff : c = m * 10 ^ n := by
      have h : (c : ℚ) = (m : ℚ) * 10 ^ n := by
        apply mul_right_cancel₀ (PublicClassificationSpecIndependent.ten_zpow_ne (-(s : ℤ)))
        rw [← eq, shift, zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0), zpow_natCast]
        ring
      exact_mod_cast h
    refine ⟨?_, by omega, ?_⟩
    · rw [coeff, Int.natAbs_mul, Int.natAbs_pow] at hc
      exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) hc
    · exact magnitude_lt ⟨c, s, hc, hs, eq⟩
  · rintro ⟨small, places, mag⟩
    rcases le_total t 0 with h | h
    · exact ⟨m, (-t).toNat, small, by omega, by rw [show -((-t).toNat : ℤ) = t by omega]⟩
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
      rw [zpow_natCast] at mag ⊢
      refine ⟨m * 10 ^ k, 0, ?_, Nat.zero_le _, by simp⟩
      have lt : |m * 10 ^ k| < (10 : ℤ) ^ digits := by exact_mod_cast mag
      exact_mod_cast (show (↑(m * 10 ^ k).natAbs : ℤ) < 10 ^ digits by simpa using lt)

theorem capacity {q : ℚ} (h : Fits 76 q) :
    ∃ c e : ℤ, c.natAbs < 2 ^ 256 ∧ -(2 ^ 63 : ℤ) ≤ e ∧ e < 2 ^ 63 ∧
      (c : ℚ) * (10 : ℚ) ^ e = q := by
  obtain ⟨c, s, hc, hs, rfl⟩ := h
  exact ⟨c, -(s : ℤ), hc.trans (by decide), by omega, by omega, rfl⟩

theorem Fits.widen {d e : ℕ} {q : ℚ} (fit : Fits d q) (le : d ≤ e) : Fits e q := by
  obtain ⟨m, s, small, scale, eq⟩ := fit
  exact ⟨m, s, small.trans_le (Nat.pow_le_pow_right (by decide) le), scale.trans le, eq⟩

theorem nines {d t : ℕ} (le : t ≤ d) :
    Fits d ((10 : ℚ) ^ d - 1) ∧ Fits d (1 - (10 : ℚ) ^ (-(t : ℤ))) := by
  have small (u : ℕ) (bound : u ≤ d) : (↑(10 ^ u - 1 : ℕ) : ℤ).natAbs < 10 ^ d := by
    rw [Int.natAbs_natCast]
    exact lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide)) (Nat.pow_le_pow_right (by decide) bound)
  refine ⟨⟨↑(10 ^ d - 1 : ℕ), 0, small d le_rfl, Nat.zero_le _, ?_⟩,
    ⟨↑(10 ^ t - 1 : ℕ), t, small t le, le, ?_⟩⟩
  · simp [Nat.cast_sub (one_le_pow₀ (by decide : (1 : ℕ) ≤ 10) (n := d))]
  · rw [Int.cast_natCast, Nat.cast_sub (one_le_pow₀ (by decide)), Nat.cast_one,
      Nat.cast_pow, Nat.cast_ofNat, sub_mul, zpow_neg, zpow_natCast,
      mul_inv_cancel₀ (by positivity), one_mul]

private theorem add_aligned {a b : ℤ} {s t d e : ℕ} (space : d + e ≤ 76)
    (ha : a.natAbs < 10 ^ d) (hb : b.natAbs < 10 ^ e) (ht : t ≤ e) (st : s ≤ t) :
    Fits 76 ((a : ℚ) * 10 ^ (-(s : ℤ)) + (b : ℚ) * 10 ^ (-(t : ℤ))) := by
  refine ⟨a * 10 ^ (t - s) + b, t, ?_, by omega, ?_⟩
  · apply lt_of_le_of_lt (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul, Int.natAbs_pow]
    change a.natAbs * 10 ^ (t - s) + b.natAbs < 10 ^ 76
    have scale := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : t - s ≤ e)
    calc
      _ < a.natAbs * 10 ^ e + 10 ^ e := add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ scale) hb
      _ = (a.natAbs + 1) * 10 ^ e := (Nat.succ_mul _ _).symm
      _ ≤ 10 ^ d * 10 ^ e := Nat.mul_le_mul_right _ ha
      _ ≤ 10 ^ 76 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) space
  · rw [show -(s : ℤ) = ((t - s : ℕ) : ℤ) + -(t : ℤ) by omega,
      zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0), zpow_natCast]
    rw [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring

theorem add_bounded {d e : ℕ} (space : d + e ≤ 76) {x y : ℚ}
    (hx : Fits d x) (hy : Fits e y) : Fits 76 (x + y) := by
  obtain ⟨a, s, ha, hs, rfl⟩ := hx
  obtain ⟨b, t, hb, ht, rfl⟩ := hy
  rcases le_total s t with st | ts
  · exact add_aligned space ha hb ht st
  · rw [add_comm]
    exact add_aligned (Nat.add_comm d e ▸ space) hb ha hs ts

theorem add {x y : ℚ} (hx : Fits 38 x) (hy : Fits 38 y) : Fits 76 (x + y) :=
  add_bounded (by decide) hx hy

theorem sub {x y : ℚ} (hx : Fits 38 x) (hy : Fits 38 y) : Fits 76 (x - y) := by
  rw [sub_eq_add_neg]
  exact add hx (neg hy)

theorem mul_digits {d e : ℕ} {x y : ℚ} (hx : Fits d x) (hy : Fits e y) :
    Fits (d + e) (x * y) := by
  obtain ⟨a, s, ha, hs, rfl⟩ := hx
  obtain ⟨b, t, hb, ht, rfl⟩ := hy
  refine ⟨a * b, s + t, ?_, Nat.add_le_add hs ht, ?_⟩
  · rw [Int.natAbs_mul, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt ha hb
  · rw [Nat.cast_add, neg_add, zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0), Int.cast_mul]
    ring

theorem mul_bounded {d e : ℕ} (space : d + e ≤ 76) {x y : ℚ}
    (hx : Fits d x) (hy : Fits e y) : Fits 76 (x * y) :=
  (mul_digits hx hy).widen space

theorem mul {x y : ℚ} (hx : Fits 38 x) (hy : Fits 38 y) : Fits 76 (x * y) :=
  mul_bounded (by decide) hx hy

end Feelite.DecimalStorage
