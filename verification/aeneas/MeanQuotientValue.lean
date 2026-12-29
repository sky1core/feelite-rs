import MeanQuotientSpec
import DivisionNormalize

namespace Feelite.MeanQuotient

open MeanQuotientSpec
open DivisionSpec (decimalValue)
open DivisionProof (decimalValue_eq)
open AggregateDecimalDownshiftSpec (Nearest signed)

private theorem represented_of_shift (m : Nat) (f t : Int) (ht : t ≤ f) :
    Represented m f t := by
  intro negative
  have shift : ((f - t).toNat : Int) + t = f := by omega
  unfold ticks
  rw [decimalValue_eq, decimalValue_eq]
  conv_lhs =>
    rw [← shift, zpow_add₀ (by decide : (10 : ℚ) ≠ 0), zpow_natCast]
  cases negative <;>
    simp [signed, Nat.cast_mul, Nat.cast_pow, mul_assoc]

private theorem nearest_of_exact (n d y : Nat) (hd : 0 < d) (hn : n = y * d) :
    Nearest n d y := by
  intro negative z
  dsimp only
  have nonzero : (d : Int) ≠ 0 := by omega
  have exact_product : signed n negative = signed y negative * (d : Int) := by
    rw [hn]
    cases negative <;> simp [signed, Nat.cast_mul]
  rw [exact_product, sub_self, abs_zero]
  refine ⟨abs_nonneg _, ?_⟩
  intro different tied
  have equal_products : signed y negative * (d : Int) = z * (d : Int) :=
    sub_eq_zero.mp (abs_eq_zero.mp tied.symm)
  exact (different (mul_right_cancel₀ nonzero equal_products).symm).elim

theorem value : ValueStatement :=
  ⟨represented_of_shift, nearest_of_exact⟩

theorem empty : EmptyStatement := by
  intro s d e t hwords hd
  refine ⟨?_, rfl, ?_⟩
  · rw [Best, hwords]
    change Nearest (0 * 10 ^ (e - t).toNat) (d.val * 10 ^ (t - e).toNat) 0
    exact nearest_of_exact _ _ _ (Nat.mul_pos hd (pow_pos (by decide) _)) (by simp)
  · intro negative
    simp [signed, decimalValue]

end Feelite.MeanQuotient
