import OrderingObservations
import OrderingPublication
import OrderingSteps
import ProgramSource

namespace Feelite.OrderingEvaluation

open Aeneas Aeneas.Std
open OperandCall.value (Value)
open PowerBudgetExtract (Poll)
open PowerBudgetExtract.eval.state (Evaluation)
open LinearOrderingExtract.eval.linear (LinearProgram)
open LinearOrderingExtract.eval.source_eval (evaluate)
open OutcomeCall.Ordering.eval (evaluate_host_aware_from_state)
open OrderingPublication (Returned)
open ProgramProof (Label mark Relates Projected Projects)

noncomputable section

def Verdict.output : Verdict → Returned
  | .truth b => .ok (.Ok (.Value (.Boolean b)))
  | .null => .ok (.Ok (.Value .Null))
  | .problem d => .ok (.Ok (.NullWithError d))
  | .stopped => .ok (.Err .Cancelled)
  | .exhausted d => .ok (.Err (.Diagnostic d))

def Verdict.stamp (id : Label) : Verdict → Verdict
  | .problem d => .problem (mark id d)
  | .exhausted d => .exhausted (mark id d)
  | v => v

def Verdict.project : Verdict → Projected
  | .truth b => .ok (.Ok (.Boolean b))
  | .null => .ok (.Ok .Null)
  | .problem d => .ok (.Err (.Diagnostic d))
  | .stopped => .ok (.Err (.Runtime .Cancelled))
  | .exhausted d => .ok (.Err (.Runtime (.Diagnostic d)))

theorem source {id : Label} {outside : Returned} (v : Verdict)
    (link : Relates id v.output outside) : outside = (v.stamp id).output := by
  cases v with
  | truth b => exact link.1 (.Boolean b) rfl
  | null => exact link.1 .Null rfl
  | problem d => exact link.2.1 d rfl
  | stopped => exact link.2.2.2 rfl
  | exhausted d => exact link.2.2.1 d rfl

theorem value {short : Projected} (v : Verdict) (link : Projects v.output short) :
    short = v.project := by
  cases v with
  | truth b => exact link.1 (.Boolean b) rfl
  | null => exact link.1 .Null rfl
  | problem d => exact link.2.1 d rfl
  | stopped => exact link.2.2 .Cancelled rfl
  | exhausted d => exact link.2.2 (.Diagnostic d) rfl

theorem finish {s t : Evaluation} {p : LinearProgram} {poll : U32 → Poll} {steps : Usize}
    (v : Verdict) (clean : t.warnings.val = [])
    (origin : ∀ x, v.inside = .Ok x → ∃ text, p.origin.operation.text p = .ok text)
    (raw : evaluate.answer.observed poll s p steps = .ok (v.inside, t)) :
    evaluate_host_aware_from_state.observed poll s p steps = v.output := by
  cases v with
  | truth b =>
    obtain ⟨text, spelling⟩ := origin (.Boolean b) rfl
    have publish : PublicationExtract.eval.publication.validate (.Boolean b) p.origin.span text = .ok (.Ok ()) := by
      simp only [PublicationExtract.eval.publication.validate, PublicationExtract.value.Value.numeric_domain,
        Std.bind_ok]
    simpa only [Verdict.output, OrderingPublication.success, clean, List.length_nil, ↓reduceIte] using
      (OrderingPublication.accepted spelling raw publish).1
  | null =>
    obtain ⟨text, spelling⟩ := origin .Null rfl
    have publish : PublicationExtract.eval.publication.validate .Null p.origin.span text = .ok (.Ok ()) := by
      simp only [PublicationExtract.eval.publication.validate, PublicationExtract.value.Value.numeric_domain,
        Std.bind_ok]
    simpa only [Verdict.output, OrderingPublication.success, clean, List.length_nil, ↓reduceIte] using
      (OrderingPublication.accepted spelling raw publish).1
  | problem d =>
    have issue := OrderingPublication.failed (f := .SemanticStop d) raw
    simp only [OrderingPublication.reports, OutcomeDelivery.withError, clean,
      List.length_nil, ↓reduceIte] at issue
    exact issue.1
  | stopped => exact OrderingPublication.stopped raw
  | exhausted _ => exact OrderingPublication.diagnostic raw

theorem finish_run {s : Evaluation} {p : LinearProgram} {poll : U32 → Poll}
    {steps : Usize} {returns : Prop}
    (v : Verdict) (clean : s.warnings.val = [])
    (origin : ∀ x, v.inside = .Ok x → ∃ text, p.origin.operation.text p = .ok text)
    (raw : RestatementView.Run returns (evaluate.answer.observed poll s p steps) (· = (v.inside, s))) :
    RestatementView.Run returns (evaluate_host_aware_from_state.observed poll s p steps)
      (fun r => .ok r = v.output) := by
  constructor
  · intro r done
    have bindReturned := NumberStorageProof.bind_returned (by
      unfold evaluate_host_aware_from_state.observed at done
      exact done)
    obtain ⟨value, executed, _⟩ := bindReturned
    have same := raw.1 value executed
    rw [same] at executed
    exact done.symm.trans (finish v clean origin executed)
  · intro h
    obtain ⟨value, executed⟩ := raw.2 h
    rw [raw.1 value executed] at executed
    obtain ⟨out, eq⟩ : ∃ out, v.output = .ok out := by cases v <;> exact ⟨_, rfl⟩
    exact ⟨out, (finish v clean origin executed).trans eq⟩

end
end Feelite.OrderingEvaluation
