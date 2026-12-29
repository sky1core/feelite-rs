import SumSpanRejectionSpec

namespace Feelite.SumSpanRejection

open SumSpanRejectionSpec
open SumGroupsSpec (coeff Ordered)
open DivisionSpec (decimalValue FitsStorage)

theorem pair : PairStatement := by
  intro impossible gaps decision zs ordered inputs x y hzs
  subst zs
  have exponentOrder : x.exponent.val ≤ y.exponent.val :=
    (List.pairwise_cons.mp ordered).1 y (by simp)
  obtain ⟨k, gap⟩ := gaps x.exponent y.exponent exponentOrder
  refine ⟨k, decide (78 ≤ k.val), gap, decision.1 k, decide_eq_true_iff, ?_⟩
  intro hit
  have threshold : 78 ≤ k.val := of_decide_eq_true hit
  have exponentLt : x.exponent.val < y.exponent.val := by
    have exactGap := gap.exact
    omega
  obtain ⟨size, noPadding, nonzero⟩ := inputs x y rfl exponentLt
  have magnitudeBound : 2 * (2 ^ 256 : Nat) ≤ 10 ^ 78 := by decide
  have low : Low (coeff x) 78 0 := by
    refine ⟨(Nat.mul_lt_mul_of_pos_left size (by decide : 0 < 2)).trans_le magnitudeBound, ?_⟩
    simpa only [Nat.zero_add, pow_one] using noPadding
  have cannotFit :=
    impossible (coeff x) (coeff y) x.exponent.val 78 0 k.val low nonzero threshold threshold
  change ¬ FitsStorage
    (decimalValue (coeff x) x.exponent.val + (decimalValue (coeff y) y.exponent.val + 0))
  rw [add_zero, ← gap.exact]
  exact cannotFit

end Feelite.SumSpanRejection
