import SumSpanRejectionSpec
import DivisionNormalize

namespace Feelite.SumSpanRejection

open SumSpanRejectionSpec
open SumBandFoldSpec (total)
open SumGroupsSpec (Decimal Group)
open DivisionSpec (coefficientValue exactValue)

private theorem term_bound (x : Decimal) (e : Int) (hx : x.exponent.val + 98 ≤ e) :
    |exactValue x| ≤ (2 : ℚ) ^ 256 * (10 : ℚ) ^ (e - 98) := by
  have magnitude : |exactValue x| = (coefficientValue x.coefficient : ℚ) *
      (10 : ℚ) ^ x.exponent.val := by
    unfold exactValue
    rw [DivisionProof.decimalValue_eq, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℚ) < 10) _)]
    cases x.negative <;> simp
  have hcoeff : (coefficientValue x.coefficient : ℚ) ≤ (2 : ℚ) ^ 256 := by
    have h : coefficientValue x.coefficient < (2 : Nat) ^ 256 :=
      DivisionProof.coefficient_bound x.coefficient
    exact_mod_cast h.le
  rw [magnitude]
  exact mul_le_mul hcoeff (zpow_le_zpow_right₀ (by norm_num) (by omega))
    (zpow_nonneg (by norm_num) _) (by positivity)

private theorem total_bound (g : Group) (bound : ℚ)
    (h : ∀ x ∈ g, |exactValue x| ≤ bound) : |total g| ≤ (g.length : ℚ) * bound := by
  induction g with
  | nil => simp [total]
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    change |exactValue x + total xs| ≤ ((xs.length + 1 : Nat) : ℚ) * bound
    rw [Nat.cast_add, Nat.cast_one, add_comm (xs.length : ℚ) 1, add_mul, one_mul]
    exact (abs_add_le _ _).trans (add_le_add hx hxs)

theorem small : SmallStatement := by
  intro g e hlen hexp
  have hcount : (g.length : ℚ) ≤ (2 : ℚ) ^ 20 := by exact_mod_cast hlen
  have hscale : 0 < (10 : ℚ) ^ (e - 98) := zpow_pos (by norm_num) _
  have hhalf : (2 : ℚ) ^ 138 < (10 : ℚ) ^ 49 := by
    exact_mod_cast (show (2 : Nat) ^ 138 < 10 ^ 49 by decide)
  have hthreshold : (2 : ℚ) ^ 276 < (10 : ℚ) ^ 98 := by
    calc
      (2 : ℚ) ^ 276 = (2 : ℚ) ^ 138 * (2 : ℚ) ^ 138 := by rw [← pow_add]
      _ < (10 : ℚ) ^ 49 * (10 : ℚ) ^ 49 :=
        mul_lt_mul hhalf hhalf.le (by positivity) (by positivity)
      _ = (10 : ℚ) ^ 98 := by rw [← pow_add]
  calc
    |total g| ≤ (g.length : ℚ) * ((2 : ℚ) ^ 256 * (10 : ℚ) ^ (e - 98)) :=
      total_bound g _ (fun x hx => term_bound x e (hexp x hx))
    _ ≤ (2 : ℚ) ^ 20 * ((2 : ℚ) ^ 256 * (10 : ℚ) ^ (e - 98)) :=
      mul_le_mul_of_nonneg_right hcount (mul_nonneg (by positivity) hscale.le)
    _ = (2 : ℚ) ^ 276 * (10 : ℚ) ^ (e - 98) := by rw [← mul_assoc, ← pow_add]
    _ < (10 : ℚ) ^ (98 : Nat) * (10 : ℚ) ^ (e - 98) :=
      mul_lt_mul_of_pos_right hthreshold hscale
    _ = (10 : ℚ) ^ e := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0)]
      congr 1
      omega

end Feelite.SumSpanRejection
