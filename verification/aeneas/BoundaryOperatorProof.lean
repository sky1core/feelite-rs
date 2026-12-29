import BoundaryArithmeticProof
import BoundaryDivisionProof

namespace Feelite.BoundaryOperatorProof

open Aeneas Aeneas.Std
open feelite.Feelite

open BoundarySpec

open RestatementView (ValidSlots)

def operatorChecked (f : BoundaryResults.OperatorRun) : Prop :=
  ∀ slots span a b, ValidSlots slots →
    BoundaryResults.arithmetic (f slots span .Plus a b) slots span (toStr "+") .Add a b ∧
    BoundaryResults.arithmetic (f slots span .Minus a b) slots span (toStr "-") .Subtract a b ∧
    BoundaryResults.arithmetic (f slots span .Multiply a b) slots span (toStr "*") .Multiply a b ∧
    ∀ kind, KindValid kind →
      BoundaryDivisionProof.divisionAtScale (f slots span (.Divide kind) a b)
        slots span (toStr "/") a b kind

theorem of_boundaries :
    BoundaryFinalStatementTypes.arithmetic → BoundaryFinalStatementTypes.division →
      BoundaryFinalStatementTypes.operator := by
  intro arithmeticHolds divisionHolds arithmetic division search domain slots span a b
  have stored := arithmeticHolds arithmetic search domain
  have divided := divisionHolds division search domain
  refine ⟨?_, ?_, ?_, fun kind valid => ?_⟩
  · simpa only [feelite.eval.numeric.arithmetic, feelite.eval.numeric.Arithmetic.text, bind_ok]
      using stored slots span (toStr "+") .Add a b
  · simpa only [feelite.eval.numeric.arithmetic, feelite.eval.numeric.Arithmetic.text, bind_ok]
      using stored slots span (toStr "-") .Subtract a b
  · simpa only [feelite.eval.numeric.arithmetic, feelite.eval.numeric.Arithmetic.text, bind_ok]
      using stored slots span (toStr "*") .Multiply a b
  · simpa only [feelite.eval.numeric.arithmetic, feelite.eval.numeric.Arithmetic.text, bind_ok]
      using divided slots span (toStr "/") a b kind valid

theorem holds : BoundaryFinalStatementTypes.operator :=
  of_boundaries BoundaryArithmeticProof.holds BoundaryDivisionProof.holds

end Feelite.BoundaryOperatorProof
