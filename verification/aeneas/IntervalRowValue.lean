import NumberConstructionProof
import BoundaryCommon
import PublicClassificationSpecEquivalence

open Aeneas Aeneas.Std

namespace Feelite.IntervalCursor

open feelite.number (Number)
open RestatementView (stored)

noncomputable section

def Exact (n : Number) (x : I64) : Prop :=
  PublicClassificationSpec.valueOf (stored n).1 = (x.val : ℚ) ∧
    PublicClassificationSpecIndependent.Allowed (x.val : ℚ) (stored n).2

theorem exact_value
    (abs : BoundaryCallerPremises.UnsignedAbsPremise feelite.core.num.I64.unsigned_abs)
    (x : I64) (n : Number) (built : feelite.number.Number.from_i64 x = .ok n) :
    Exact n x := by
  obtain ⟨m, run, signed, allowed⟩ := NumberConstructionProof.integers_holds.1 abs x
  have same : m = n := Result.ok_injective (run.symm.trans built)
  subst m
  refine ⟨?_, allowed⟩
  rw [← signed, BoundaryCommon.valueOf_eq]
  unfold PublicClassificationSpecIndependent.signedValue PublicClassificationSpecIndependent.exactValue PublicClassificationSpecIndependent.valueOf
  rw [← PublicClassificationSpecIndependent.coefficientValue_eq]
  cases (stored n).1.negative <;> simp

end
end Feelite.IntervalCursor
