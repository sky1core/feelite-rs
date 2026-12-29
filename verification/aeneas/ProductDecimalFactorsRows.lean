import ProductDecimalFactorsSpec
import Mathlib.Data.Nat.Prime.Defs

namespace Feelite.ProductDecimalFactors

open ProductDecimalFactorsSpec
open DivisionSpec (coefficientValue)
open feelite_decnum (Uint256)

private theorem mul_mod_ne_zero {p a b : Nat} (prime : Nat.Prime p)
    (ha : a % p ≠ 0) (hb : b % p ≠ 0) : (a * b) % p ≠ 0 := by
  intro hab
  rcases prime.dvd_mul.mp (Nat.dvd_iff_mod_eq_zero.mpr hab) with h | h
  · exact ha (Nat.dvd_iff_mod_eq_zero.mp h)
  · exact hb (Nat.dvd_iff_mod_eq_zero.mp h)

theorem rows_value {xs : List Uint256} {rs : List Factors} (h : List.Forall₂ Exact xs rs) :
    (xs.map coefficientValue).prod = residual rs * 2 ^ twos rs * 5 ^ fives rs ∧
    0 < residual rs ∧ residual rs % 2 ≠ 0 ∧ residual rs % 5 ≠ 0 := by
  induction h with
  | nil => decide
  | @cons x r xs rs head _ ih =>
    obtain ⟨value, positive, odd, noFive⟩ := ih
    refine ⟨?_, Nat.mul_pos head.positive positive,
      mul_mod_ne_zero Nat.prime_two head.odd odd,
      mul_mod_ne_zero Nat.prime_five head.noFive noFive⟩
    rw [List.map_cons, List.prod_cons, head.value, value]
    change _ = coefficientValue r.1 * residual rs *
      2 ^ (r.2.1.val + twos rs) * 5 ^ (r.2.2.val + fives rs)
    simp only [pow_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem prefix_le_residual {rs : List Factors} (hp : 0 < residual rs)
    (front tail : List Factors) (he : rs = front ++ tail) : residual front ≤ residual rs := by
  subst rs
  simp only [residual, List.map_append, List.prod_append_nat] at hp ⊢
  exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left hp)

end Feelite.ProductDecimalFactors
