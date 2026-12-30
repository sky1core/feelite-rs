import RestatementView
import IntegerBoundary
import CoreWorld.IntegerProjectionFixedI64
import CoreWorld.IntegerProjectionSpecEquivalence

namespace Feelite.IntegerProjection

open Aeneas Aeneas.Std
open BoundarySpec (Number)
open RestatementView
open feelite.Feelite
open feelite.feelite_decnum.fixed_index (FixedI64 fixed_i64)

def Within (i : ℤ) : Prop := -(2 ^ 63 : ℤ) ≤ i ∧ i < 2 ^ 63

instance (i : ℤ) : Decidable (Within i) := by unfold Within; infer_instance

def Correct (q : ℚ) : FixedI64 → Prop
  | .Integer i => q = i.val
  | .Fractional => q.den ≠ 1
  | .Range => q.den = 1 ∧ ¬ Within q.num

def Checks.projection : Prop :=
  ∀ n : Number,
    ∃ r, (do
      let input ← operand (stored n).1
      fixed_i64 input) = .ok r ∧ Correct (RestatementView.value (stored n).1) r

def Checks.project : Prop :=
  IntegerProjectionPremises.Contracts → Checks.projection

def Checks.projectFromWords : Prop :=
  IntegerBoundary.Calls → Checks.projection

private theorem within_rat (q : ℚ) (integer : q.den = 1) (within : Within q.num) :
    (IntegerProjectionSpecIndependent.i64Min : ℚ) ≤ q ∧ q ≤ (IntegerProjectionSpecIndependent.i64Max : ℚ) := by
  rw [← (Rat.den_eq_one_iff q).mp integer]
  unfold IntegerProjectionSpecIndependent.i64Min IntegerProjectionSpecIndependent.i64Max
  unfold Within at within
  exact_mod_cast show -(2 ^ 63 : ℤ) ≤ q.num ∧ q.num ≤ 2 ^ 63 - 1 by omega

theorem project : Checks.project := by
  intro ints n
  let d := (stored n).1
  refine ⟨_, IntegerProjectionProofs.fixedI64_holds ints d, ?_⟩
  have allowed := (IntegerProjectionSpecEquivalence.fixedI64_allowed_iff d _).1 rfl
  have source : IntegerProjectionSpecIndependent.value d = RestatementView.value d :=
    (IntegerProjectionSpecEquivalence.exactValue_eq_value d).symm.trans
      (BoundaryFinalStatementTypes.storage_value_eq d).symm
  generalize IntegerProjectionSpec.requiredFixedI64 d = result at allowed ⊢
  cases result with
  | Integer i => exact source.symm.trans allowed
  | Fractional =>
    rw [← source]
    exact fun h => allowed ((IntegerProjectionSpecIndependent.isInteger_iff _).mpr h)
  | Range =>
    have int := (IntegerProjectionSpecIndependent.isInteger_iff _).mp allowed.1
    rw [source] at int
    refine ⟨int, fun h => allowed.2 ?_⟩
    exact source.symm ▸ within_rat (RestatementView.value d) int h

theorem projectFromWords : Checks.projectFromWords :=
  fun c => project (IntegerBoundary.contracts c)

end Feelite.IntegerProjection
