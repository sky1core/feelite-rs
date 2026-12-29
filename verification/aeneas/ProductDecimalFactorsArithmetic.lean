import ProductDecimalFactorsSpec
import Mathlib.Data.Nat.Prime.Basic

namespace Feelite.ProductDecimalFactors

open ProductDecimalFactorsSpec

theorem restore_value (rs : List Factors) :
    residual rs * 2 ^ twos rs * 5 ^ fives rs =
      stripped rs * 10 ^ min (twos rs) (fives rs) := by
  let k := min (twos rs) (fives rs)
  have fiveExponent : fives rs - twos rs + k = fives rs :=
    (congrArg (fun m => fives rs - twos rs + m) (Nat.min_comm (twos rs) (fives rs))).trans
      (Nat.sub_add_min_cancel (fives rs) (twos rs))
  rw [stripped, show (10 : Nat) = 2 * 5 by rfl, Nat.mul_pow]
  calc
    _ = residual rs * (2 ^ (twos rs - fives rs) * 2 ^ k) *
          (5 ^ (fives rs - twos rs) * 5 ^ k) := by
      rw [← Nat.pow_add, ← Nat.pow_add, Nat.sub_add_min_cancel (twos rs) (fives rs), fiveExponent]
    _ = _ := by
      simp only [Nat.mul_assoc]
      rw [Nat.mul_left_comm (2 ^ k) (5 ^ (fives rs - twos rs))]

theorem residual_le_stripped (rs : List Factors) : residual rs ≤ stripped rs := by
  unfold stripped
  exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))

private theorem prime_not_dvd_mul_pow {p r q k : Nat} (hp : Nat.Prime p)
    (hr : r % p ≠ 0) (hq : ¬ p ∣ q) : ¬ p ∣ r * q ^ k :=
  hp.not_dvd_mul (fun h => hr (Nat.mod_eq_zero_of_dvd h))
    (fun h => hq (hp.dvd_of_dvd_pow h))

theorem no_trailing_zero {rs : List Factors} (ho : residual rs % 2 ≠ 0)
    (hf : residual rs % 5 ≠ 0) : stripped rs % 10 ≠ 0 := by
  intro hz
  have hd : 10 ∣ stripped rs := Nat.dvd_of_mod_eq_zero hz
  rcases le_total (twos rs) (fives rs) with h | h
  · have h₂ := dvd_trans (show 2 ∣ (10 : Nat) by decide) hd
    rw [stripped, Nat.sub_eq_zero_of_le h, pow_zero, Nat.mul_one] at h₂
    exact prime_not_dvd_mul_pow Nat.prime_two ho (by decide) h₂
  · have h₅ := dvd_trans (show 5 ∣ (10 : Nat) by decide) hd
    rw [stripped, Nat.sub_eq_zero_of_le h, pow_zero, Nat.mul_one] at h₅
    exact prime_not_dvd_mul_pow Nat.prime_five hf (by decide) h₅

theorem excess_overflow {rs : List Factors} (hp : 0 < residual rs)
    (h : 255 < twos rs - fives rs ∨ 255 < fives rs - twos rs) : 2 ^ 256 ≤ stripped rs := by
  rcases h with h | h
  · calc
      2 ^ 256 ≤ 2 ^ (twos rs - fives rs) := Nat.pow_le_pow_right (by decide) h
      _ ≤ residual rs * 2 ^ (twos rs - fives rs) := Nat.le_mul_of_pos_left _ hp
      _ ≤ stripped rs := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  · calc
      2 ^ 256 ≤ 5 ^ 256 := Nat.pow_le_pow_left (by decide) _
      _ ≤ 5 ^ (fives rs - twos rs) := Nat.pow_le_pow_right (by decide) h
      _ ≤ stripped rs := Nat.le_mul_of_pos_left _ (Nat.mul_pos hp (Nat.pow_pos (by decide)))

end Feelite.ProductDecimalFactors
