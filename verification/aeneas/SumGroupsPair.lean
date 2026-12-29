import SumGroupsSpec
import DivisionWordProofs

namespace Feelite.SumGroups

open Aeneas.Std
open SumGroupsSpec

private theorem coeff_natAbs (x : Decimal) : (coeff x).natAbs = magnitude x := by
  cases h : x.negative <;> simp [coeff, h]

theorem pair_inputs : PairStatement := by
  intro xs reduced x y hxs hgap
  subst xs
  have hx := reduced x (by simp)
  have hy := reduced y (by simp)
  have hy_max : y.exponent.val ≤ I64.max := by
    simpa only [IScalar.rMax_eq_max, IScalar.max_IScalarTy_I64_eq] using y.exponent.hrBounds.2
  refine ⟨?_, ?_, ?_⟩
  · rw [coeff_natAbs]
    exact DivisionProof.coefficient_bound x.coefficient
  · intro hdiv
    have hmag := Int.natAbs_dvd_natAbs.mpr hdiv
    rw [coeff_natAbs] at hmag
    exact hx.2 (hgap.trans_le hy_max) (Nat.mod_eq_zero_of_dvd hmag)
  · intro hzero
    apply hy.1
    simpa only [coeff_natAbs, Int.natAbs_zero] using congrArg Int.natAbs hzero

end Feelite.SumGroups
