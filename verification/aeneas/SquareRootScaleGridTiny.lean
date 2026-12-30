import SquareRootScaleGridSpec

namespace Feelite.SquareRootScaleGrid

open SquareRootScaleGridSpec
open DivisionCorePremises (radix)

private theorem radix_le_decimal : radix ≤ 10 ^ 20 := by decide

theorem tiny : TinyStatement := by
  intro w n d k hn hd hk
  calc
    4 * n < 4 * radix ^ w := Nat.mul_lt_mul_of_pos_left hn (by decide)
    _ ≤ 4 * (10 ^ 20) ^ w := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left radix_le_decimal w)
    _ ≤ 10 ^ (20 * w + 2) := by
      rw [Nat.pow_add' 10 (20 * w) 2, Nat.pow_mul]
      exact Nat.mul_le_mul_right _ (by decide)
    _ ≤ 10 ^ k := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hk)
    _ ≤ d * 10 ^ k := Nat.le_mul_of_pos_left _ hd

end Feelite.SquareRootScaleGrid
