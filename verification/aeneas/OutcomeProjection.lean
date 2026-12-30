import OutcomeCalls

namespace Feelite.OutcomeDelivery

open Aeneas Aeneas.Std
open OutcomeCall.outcome (EvaluationOutcome)
open OutcomeCall.eval (semantic_outcome)
open OperandCall.«syntax».ast (Op)
open feelite.diagnostic (Diagnostic)

theorem value_result (o : EvaluationOutcome) :
    EvaluationOutcome.into_value_result o = .ok (match o with
      | .Value x | .WithWarnings x _ none => .Ok x
      | .NullWithError d | .Invalid _ d | .WithWarnings _ _ (some d) => .Err d) := by
  cases o with
  | WithWarnings _ _ error => cases error <;> rfl
  | _ => rfl

theorem at_source (d : Diagnostic) (label : Option (feelite.alloc.rcs.arc.Arc Str))
    (copy : ∀ id, label = some id → feelite.alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone
      feelite.alloc.alloc.Global.Insts.CoreAllocAllocatorClone id = .ok id) :
    Diagnostic.at_source d label = .ok { d with source_id := label } := by
  cases label with
  | none => simp only [Diagnostic.at_source, feelite.core.option.Option.Insts.CoreCloneClone.clone,
      Std.bind_ok]
  | some id =>
    simp only [Diagnostic.at_source, feelite.core.option.Option.Insts.CoreCloneClone.clone,
      copy id rfl, Std.bind_ok]

def withError (w : alloc.vec.Vec Diagnostic) (d : Diagnostic) : EvaluationOutcome :=
  if w.val.length = 0 then .NullWithError d else .WithWarnings .Null w (some d)

theorem semantic (w : alloc.vec.Vec Diagnostic) (d : Diagnostic) :
    semantic_outcome d w = .ok (withError w d) ∧
    EvaluationOutcome.into_value_result (withError w d) = .ok (.Err d) := by
  simp only [semantic_outcome, alloc.vec.Vec.is_empty, Std.bind_ok, withError]
  split <;> simp_all <;> rfl

theorem operator_text (op : Op) : ∃ s, op.text = .ok s := by
  cases op <;> exact ⟨_, rfl⟩

end Feelite.OutcomeDelivery
#print axioms Feelite.OutcomeDelivery.value_result
#print axioms Feelite.OutcomeDelivery.at_source
#print axioms Feelite.OutcomeDelivery.semantic
#print axioms Feelite.OutcomeDelivery.operator_text
