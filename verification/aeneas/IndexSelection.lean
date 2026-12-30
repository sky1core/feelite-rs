import RestatementView
import IndexOperand
import LinearIndex
namespace Feelite.IndexSelection
open Aeneas Aeneas.Std
open BoundarySpec (Outcome)
open OperandCall.value (Value Collection)
open OutcomeCall.«syntax».ast (Expr)

theorem selected :
  feelite.Feelite.IntegerProjectionPremises.Contracts → IndexOperand.Library → PowerDiagnostics.Text →
  ∀ (selector : Expr) (operation : Str) (items : Collection Value) (value : Value),
    (match value with
      | .Number (.Wide _) => RestatementView.WideReads
      | _ => True) →
    let expected := IndexOperand.answer selector operation (IndexOperand.rows items).val value
    let run := LinearIndexExtract.eval.source_eval.finish_filter_index selector.span operation items value
    match expected with
    | .Ok (.Number (.Wide p)) =>
      RestatementView.WideCopyValue → RestatementView.Run (RestatementView.CloneReturns p) run (· = expected)
    | _ => run = .ok expected :=
  IndexOperand.selected

theorem selectedFromWords :
  IntegerBoundary.Calls → IndexOperand.Library → PowerDiagnostics.Text →
  ∀ (selector : Expr) (operation : Str) (items : Collection Value) (value : Value),
    (match value with
      | .Number (.Wide _) => RestatementView.WideReads
      | _ => True) →
    let expected := IndexOperand.answer selector operation (IndexOperand.rows items).val value
    let run := LinearIndexExtract.eval.source_eval.finish_filter_index selector.span operation items value
    match expected with
    | .Ok (.Number (.Wide p)) =>
      RestatementView.WideCopyValue → RestatementView.Run (RestatementView.CloneReturns p) run (· = expected)
    | _ => run = .ok expected :=
  IndexOperand.selectedFromWords

end Feelite.IndexSelection

#print axioms Feelite.IndexSelection.selected
#print axioms Feelite.IndexSelection.selectedFromWords
