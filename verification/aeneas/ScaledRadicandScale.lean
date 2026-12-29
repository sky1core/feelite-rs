import ScaledRadicandSpec

namespace Feelite.ScaledRadicand

open ScaledRadicandSpec

theorem scale : ScaleStatement := by
  intro c w u d t a i j k h positive drop grow cut tail expansion
  have numerator : (u * d + t) * 10 ^ k + a = c * 10 ^ h := by
    rw [← expansion]
    by_cases noGrowth : h = 0
    · simpa only [noGrowth, pow_zero, Nat.mul_one] using cut.symm
    · have noDrop : k = 0 := by omega
      have noTail : a = 0 := by
        rw [noDrop, pow_zero] at tail
        omega
      simp only [noDrop, noTail, pow_zero, Nat.mul_one, Nat.add_zero] at cut ⊢
      rw [cut]
  have exponents : h + j = i + k := by omega
  refine ⟨Nat.mul_pos positive (Nat.pow_pos (by decide)),
    Nat.mul_pos positive (Nat.pow_pos (by decide)), ?_⟩
  calc
    _ = c * d * 10 ^ (h + j) := by
      rw [numerator, pow_add (10 : Nat) h j]
      ac_rfl
    _ = c * d * (10 ^ i * 10 ^ k) := by rw [exponents, pow_add]
    _ = _ := by ac_rfl

end Feelite.ScaledRadicand
