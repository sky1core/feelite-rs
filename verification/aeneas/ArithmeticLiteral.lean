import RestatementView
import NumberLiteral
import NumberConstructionProof
import BoundaryCommon
import DecimalStorage
namespace Feelite.ArithmeticLiteral
open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage
open NumberConstructionSpec (literalValue DecimalPrefix)
open NumberLiteral (FoldPremise actualFold)
open feelite.number.literal (DecimalDigits)
noncomputable section

def Within (d : DecimalDigits) : Prop :=
  DecimalPrefix d ∧
    (d.kept.val = 0 ∨ (-38 ≤ d.exponent.val ∧ (d.kept.val : Int) + d.exponent.val ≤ 38))


def Checks.convert : Prop :=
  FoldPremise actualFold → ∀ d : DecimalDigits, Within d →
    ∃ n, d.into_number = .ok n ∧ Holds (RestatementView.stored n) (literalValue d) ∧ (RestatementView.stored n).2 = .Ok ()


theorem convert : Checks.convert := by
  intro fold d input
  have publish := NumberInputs.literalBounds d input.1 input.2
  obtain ⟨n, run, same, allowed⟩ :=
    NumberConstructionProof.literal_holds fold d input.1 publish
  let v := RestatementView.stored n
  have valueEq : value v = PublicClassificationSpecIndependent.signedValue v.1 := by
    rw [value, BoundaryCommon.valueOf_eq]
    unfold PublicClassificationSpecIndependent.signedValue PublicClassificationSpecIndependent.exactValue PublicClassificationSpecIndependent.valueOf
    rw [← PublicClassificationSpecIndependent.coefficientValue_eq]
    cases v.1.negative <;> simp
  have classified : Classified v :=
    (allowedResult_iff_signedValue v.1 v.2).mpr (same.symm ▸ allowed)
  have domainOk : v.2 = .Ok () := by
    cases status : v.2 with
    | Ok u => cases u; rfl
    | Err why =>
      rw [show (RestatementView.stored n).2 = .Err why from status] at allowed
      cases why with
      | Overflow => exact (allowed publish).elim
      | FractionalPrecision | Precision => exact (allowed.1 publish).elim
  exact ⟨n, run, ⟨valueEq.trans same, classified⟩, domainOk⟩

end
end Feelite.ArithmeticLiteral
