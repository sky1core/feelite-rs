import OperationBudgetProbe
import RoundedPowerDriverSpec

namespace Feelite.PowerAccountSpend

open Aeneas Aeneas.Std
open PowerBudgetExtract
open PowerBudgetExtract.eval.state (Evaluation)
open Feelite.RoundedPowerDriver (Ended spend)

abbrev Reply := core.result.Result Unit outcome.RuntimeFailure
abbrev Packet := Reply × Evaluation

def observe (isStop : outcome.RuntimeFailure → Bool) (packet : Packet) :
    (Usize ⊕ Ended) × Usize :=
  let (reply, state) := packet
  match reply with
  | .Ok _ => (.inl state.operations, state.operations)
  | .Err failure => (.inr (if isStop failure then .stopped else .limit), state.operations)

theorem zero (state : Evaluation) (span : diagnostic.Span) (operation : Str) :
    eval.account_data state span operation 0#usize = .ok (.Ok (), state) := by
  simp [eval.account_data]

theorem positive_forwards {state : Evaluation} {span : diagnostic.Span} {operation : Str}
    {units : Usize} {reply : Reply} {next : Evaluation}
    (nonzero : units ≠ 0#usize)
    (passed : Evaluation.spend_data state span operation units = .ok (reply, next)) :
    eval.account_data state span operation units = .ok (reply, next) := by
  cases reply <;>
    simp [eval.account_data, nonzero, passed, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Std.bind_ok, bind_tc_ok]

def Debit (isStop : outcome.RuntimeFailure → Bool) (stop : Bool)
    (state : Evaluation) (span : diagnostic.Span) (operation : Str) (units : Usize) : Prop :=
  if stop then
    ∃ f, isStop f = true ∧
      Evaluation.spend_data state span operation units = .ok (.Err f, state)
  else
    match Usize.checked_sub state.operations units with
    | none =>
      ∃ f, isStop f = false ∧
        Evaluation.spend_data state span operation units = .ok (.Err f, state)
    | some left =>
      ∃ next, next.operations = left ∧
        Evaluation.spend_data state span operation units = .ok (.Ok (), next)

private noncomputable abbrev validate :=
  Evaluation.spend_data.closure.Insts.CoreOpsFunctionFnOnceTupleDiagnostic

structure Failures (isStop : outcome.RuntimeFailure → Bool) : Prop where
  stopped : isStop .Cancelled = true
  diagnostic : ∀ e, ∃ f, outcome.RuntimeFailure.Insts.CoreConvertFromDiagnostic.from e = .ok f ∧
    isStop f = false

def isStopped : outcome.RuntimeFailure → Bool
  | .Cancelled => true
  | _ => false

theorem failures : Failures isStopped := by
  constructor
  · rfl
  · intro d
    exact ⟨.Diagnostic d, rfl, rfl⟩

def OptionResult : Prop :=
  (∀ (v : Usize) args, core.option.Option.ok_or_else validate (some v) args = .ok (.Ok v)) ∧
  (∀ args d, validate.call_once args () = .ok d →
    core.option.Option.ok_or_else validate (none : Option Usize) args = .ok (.Err d))

def Checked (state : Evaluation) (stop : Bool) : Prop :=
  evaluation_context.EvaluationContext.is_cancelled state.context = .ok stop

def LimitError (span : diagnostic.Span) (operation : Str) : Prop :=
  ∃ d, validate.call_once (span, operation) () = .ok d

theorem debit {isStop : outcome.RuntimeFailure → Bool} {stop : Bool}
    {state : Evaluation} {span : diagnostic.Span} {operation : Str} {units : Usize}
    (mapping : Failures isStop) (opt : OptionResult) (test : Checked state stop)
    (diagnostic : stop = false → Usize.checked_sub state.operations units = none →
      LimitError span operation) :
    Debit isStop stop state span operation units := by
  cases stop with
  | true =>
    have checked : evaluation_context.EvaluationContext.is_cancelled state.context = .ok true := test
    simp only [Debit, ite_true]
    refine ⟨.Cancelled, mapping.stopped, ?_⟩
    simp only [Evaluation.spend_data, checked, Std.bind_ok, ite_true]
  | false =>
    have checked : evaluation_context.EvaluationContext.is_cancelled state.context = .ok false :=
      test
    cases h : Usize.checked_sub state.operations units with
    | some left =>
      simp only [Debit, Bool.false_eq_true, ite_false, h]
      refine ⟨{state with operations := left}, rfl, ?_⟩
      have ok := opt.1 left (span, operation)
      simp only [Evaluation.spend_data, checked, Std.bind_ok,
        Bool.false_eq_true, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch, lift, h, ok]
    | none =>
      obtain ⟨d, diag⟩ := diagnostic rfl h
      obtain ⟨f, convert, kind⟩ := mapping.diagnostic d
      simp only [Debit, Bool.false_eq_true, ite_false, h]
      refine ⟨f, kind, ?_⟩
      simp only [Evaluation.spend_data, checked, Std.bind_ok,
        Bool.false_eq_true, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch, lift, h, opt.2 _ _ diag,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        convert, bind_tc_ok]

noncomputable def accountObserved (isStop : outcome.RuntimeFailure → Bool)
    (state : Evaluation) (span : diagnostic.Span) (operation : Str) (units : Usize) :
    Result ((Usize ⊕ Ended) × Usize) := do
  let packet ← eval.account_data state span operation units
  Result.ok (observe isStop packet)

theorem matches_spend (isStop : outcome.RuntimeFailure → Bool) (stop : Bool)
    (state : Evaluation) (span : diagnostic.Span) (operation : Str) (units : Usize)
    (debit : units ≠ 0#usize → Debit isStop stop state span operation units) :
    accountObserved isStop state span operation units =
      .ok (match spend stop state.operations units with
      | .inl left => (.inl left, left)
      | .inr ended => (.inr ended, state.operations)) := by
  by_cases z : units = 0#usize
  · subst units
    simp [accountObserved, zero, observe, spend]
  · have spec := debit z
    cases stop with
    | true =>
      obtain ⟨f, s, h⟩ := (by simpa [Debit] using spec :
        ∃ f, isStop f = true ∧ Evaluation.spend_data state span operation units = .ok (.Err f, state))
      simp [accountObserved, positive_forwards z h, observe, s, spend, z]
    | false =>
      cases hsub : Usize.checked_sub state.operations units with
      | none =>
        obtain ⟨f, s, h⟩ := (by simpa [Debit, hsub] using spec :
          ∃ f, isStop f = false ∧ Evaluation.spend_data state span operation units = .ok (.Err f, state))
        simp [accountObserved, positive_forwards z h, observe, s, spend, z, hsub]
      | some left =>
        obtain ⟨next, s, h⟩ := (by simpa [Debit, hsub] using spec :
          ∃ next, next.operations = left ∧ Evaluation.spend_data state span operation units = .ok (.Ok (), next))
        simp [accountObserved, positive_forwards z h, observe, s, spend, z, hsub]

end Feelite.PowerAccountSpend

#print axioms Feelite.PowerAccountSpend.zero
#print axioms Feelite.PowerAccountSpend.positive_forwards
#print axioms Feelite.PowerAccountSpend.failures
#print axioms Feelite.PowerAccountSpend.debit
#print axioms Feelite.PowerAccountSpend.matches_spend
