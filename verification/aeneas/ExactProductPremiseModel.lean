import ExactProductSpec
import MeanKernelModel
import ExpLogKernelPremiseModel
import Batteries.Tactic.OpenPrivate

namespace Feelite.ExactProductSpec

open Aeneas Aeneas.Std
open Feelite.DecimalNormalization (trailingModel trailing_correct decimal_pos divInPlace
  divSeparate divInPlace_correct divSeparate_correct)
open DivisionCorePremises (rPositionModel)
open private firstMutModel from MeanKernelModel
open private unsignedAbsModel unsignedAbsModel_satisfies from ExpLogKernelPremiseModel

private theorem mulBound (x y c w : U64) :
    x.val * y.val + c.val + w.val < 2 ^ 64 * 2 ^ 64 := by
  have hx := U64.lt_succ_max x
  have hy := U64.lt_succ_max y
  have hc := U64.lt_succ_max c
  have hw := U64.lt_succ_max w
  have hm : x.val * y.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  norm_num at hm ⊢
  omega

private def multiplyModel (x y c w : U64) : Result (U64 × U64) :=
  let n := x.val * y.val + c.val + w.val
  .ok (U64.ofNatCore (n % 2 ^ 64) (Nat.mod_lt _ (by decide)),
    U64.ofNatCore (n / 2 ^ 64) ((Nat.div_lt_iff_lt_mul (by decide)).mpr (mulBound x y c w)))

private theorem multiplyModel_holds (x y c w : U64) :
    ∃ low high, multiplyModel x y c w = .ok (low, high) ∧
      low.val + 2 ^ 64 * high.val = x.val * y.val + c.val + w.val :=
  ⟨_, _, rfl, Nat.mod_add_div ..⟩

theorem jointlySatisfiable : Satisfiable :=
  ⟨rPositionModel, multiplyModel, fun w => .ok (trailingModel w), divInPlace, divSeparate,
    @firstMutModel, unsignedAbsModel, {
      search := fun _ _ _ rest h => ⟨rest, h⟩
      multiply := multiplyModel_holds
      zeros := fun w => ⟨trailingModel w, rfl, trailing_correct w⟩
      divide := divInPlace_correct
      separate := fun words out d _ decimal room =>
        divSeparate_correct words out d (decimal_pos decimal) room
      firstMut := fun _ => ⟨_, rfl, by split <;> intros <;> rfl⟩
      unsignedAbs := unsignedAbsModel_satisfies
    }⟩

#print axioms jointlySatisfiable

end Feelite.ExactProductSpec
