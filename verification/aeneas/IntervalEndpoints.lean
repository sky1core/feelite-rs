import RestatementView
import IntervalBuilder
import IntegerBoundary
import IntervalList
import IntervalObservations
import PowerDiagnostics
import CoreWorld.IntegerProjectionBoundedIntegerEndpoint
import BoundarySpec
import BoundaryFinalStatementTypes

namespace Feelite.IntervalEndpoints

open Aeneas Aeneas.Std
open BoundarySpec (Outcome Span Failure Number)
open RestatementView
open OperandCall.value (Value)
open PowerDiagnostics (Text)
open LinearIntervalExtract.eval.source_eval (Iteration open_iteration endpoint_number)
open LinearIntervalExtract.eval.linear (IterationSite)
open LinearIntervalExtract.eval (iteration_endpoint)
open LinearIntervalExtract.eval.failure (subset_stop)
open feelite.Feelite
open private make from PowerDiagnostics

noncomputable section

def reject (span : Span) (operation reason : Str) : Failure :=
  .SubsetStop ⟨span, .Borrowed (toStr "SUBSET_UNSUPPORTED"), operation, reason, none, toStr ""⟩

def permitted (i : ℤ) : Prop := -(10 ^ 18 : ℤ) < i ∧ i < 10 ^ 18

def Endpoint (span : Span) (op : Str) (q : ℚ) : Outcome I64 → Prop
  | .Ok i => q = i.val ∧ permitted i.val
  | .Err e =>
    q.den ≠ 1 ∧ e = reject span op (toStr "an iteration endpoint needs an exact integer") ∨
    q.den = 1 ∧ ¬ permitted q.num ∧
      e = reject span op (toStr "iteration endpoints must satisfy absolute value < 10^18")

private theorem rejected (text : Text) (span : Span) (op : Str) (reason : String)
    (h : reason.toByteArray.size ≤ U32.max) :
    subset_stop span op (toStr reason h) = .ok (reject span op (toStr reason h)) := by
  simp only [subset_stop, make text, Std.bind_ok, feelite.diagnostic.Diagnostic.at_operation,
    core.convert.IntoFrom.into, text.2.1, reject]

theorem project (text : Text) (ints : IntegerProjectionPremises.Contracts) (span : Span) (op : Str)
    (n : Number) (reads : IsNarrow n ∨ WideReads) :
    ∃ r, iteration_endpoint span op n = .ok r ∧
      Endpoint span op (RestatementView.value (stored n).1) r := by
  let d := (stored n).1
  have operand := BoundaryFinalStatementTypes.operand_of_search
    ints.rPositionHolds n (fun wide => reads.resolve_left wide)
  obtain ⟨ref, refRun⟩ := BoundaryFinalStatementTypes.operand_returns ints.rPositionHolds d
  obtain ⟨required, run, allowed⟩ := IntegerProjectionMapOrDischarged.iterationEndpoint
    (IntegerProjectionMapOrDischarged.remaining_iff_contracts.mpr ints) d
  have refRun' : IntegerProjectionSpec.operand d = .ok ref := refRun
  have kernel : feelite.feelite_decnum.fixed_index.bounded_integer_endpoint ref = .ok required := by
    simpa only [refRun', Std.bind_ok] using run
  simp only [iteration_endpoint, operand.trans refRun, kernel, Std.bind_ok]
  have value_eq : RestatementView.value d = IntegerProjectionSpec.exactValue d :=
    (BoundaryFinalStatementTypes.storage_value_eq d).trans rfl
  rw [value_eq]
  cases required with
  | Ok i => exact ⟨.Ok i, rfl, allowed.1.symm, allowed.2⟩
  | Err e =>
    cases e <;> simp only [core.result.Result.map_err,
      iteration_endpoint.closure.Insts.CoreOpsFunctionFnOnceTupleIntegerEndpointErrorEvaluationFailure.call_once,
      Std.uncurry_apply_pair, rejected text, bind_tc_ok]
    · exact ⟨.Err (reject span op (toStr "an iteration endpoint needs an exact integer")),
        rfl, Or.inl ⟨allowed, rfl⟩⟩
    · obtain ⟨a,b⟩ := allowed
      exact ⟨.Err (reject span op (toStr "iteration endpoints must satisfy absolute value < 10^18")),
        rfl, Or.inr ⟨a, by unfold permitted; omega, rfl⟩⟩

def reversed (span : Span) (op : Str) : Failure :=
  reject span op (toStr "an iteration interval must be ascending")

theorem open_refused (text : Text) (point : IterationSite) (last : Span) (operation : Str)
    (a b : Number) (exit : Failure) (kind : point.kind = .For)
    (failure :
      iteration_endpoint point.source operation a = .ok (.Err exit) ∨
      (∃ lo, iteration_endpoint point.source operation a = .ok (.Ok lo) ∧
        iteration_endpoint last operation b = .ok (.Err exit)) ∨
      (∃ lo hi, iteration_endpoint point.source operation a = .ok (.Ok lo) ∧
        iteration_endpoint last operation b = .ok (.Ok hi) ∧ hi.val < lo.val ∧
        exit = reversed last operation)) :
    open_iteration point operation (.Number a) (some (last, .Number b)) = .ok (.Err exit) := by
  rw [IntervalList.open_numbers point last operation a b kind]
  rcases failure with left | ⟨lo, left, right⟩ | ⟨lo, hi, left, right, descending, rfl⟩
  · simp only [left, Std.bind_ok]
  · simp only [left, right, Std.bind_ok]
  · have order : lo > hi := descending
    have failure : subset_stop last operation (toStr "an iteration interval must be ascending") =
        .ok (reversed last operation) := rejected text last operation _ _
    simp only [left, right, Std.bind_ok, ite_eq_left order, failure]

def mismatch (span : Span) (operation : Str) : Failure :=
  .SemanticStop ⟨span, .Borrowed (toStr "TYPE_MISMATCH"), operation,
    toStr "an iteration endpoint must be a number", none, toStr ""⟩

private theorem type_error (text : Text) (span : Span) (operation : Str) :
    LinearIntervalExtract.eval.failure.type_error span operation
      (toStr "an iteration endpoint must be a number") = .ok (mismatch span operation) := by
  simp only [LinearIntervalExtract.eval.failure.type_error, OperandCall.eval.failure.type_error, make text,
    Std.bind_ok, feelite.diagnostic.Diagnostic.at_operation, core.convert.IntoFrom.into, text.2.1,
    feelite.eval.failure.semantic_stop, mismatch]

def Opened (left last : Span) (operation : Str) (a b : Value)
    (result : Outcome (Option Iteration)) : Prop :=
  match a, b with
  | .Number x, .Number y =>
    (∃ e, Endpoint left operation (RestatementView.value (stored x).1) (.Err e) ∧ result = .Err e) ∨
    (∃ lo e, Endpoint left operation (RestatementView.value (stored x).1) (.Ok lo) ∧ Endpoint last operation (RestatementView.value (stored y).1) (.Err e) ∧
      result = .Err e) ∨
    ∃ lo hi, Endpoint left operation (RestatementView.value (stored x).1) (.Ok lo) ∧ Endpoint last operation (RestatementView.value (stored y).1) (.Ok hi) ∧
      (hi.val < lo.val ∧ result = .Err (reversed last operation) ∨
        lo.val ≤ hi.val ∧ result = .Ok (some ⟨.Inclusive lo hi, .List IntervalBuilder.empty⟩))
  | .Null, .Null => result = .Ok none
  | .Null, .Number y =>
    (∃ e, Endpoint last operation (RestatementView.value (stored y).1) (.Err e) ∧ result = .Err e) ∨
    (∃ hi, Endpoint last operation (RestatementView.value (stored y).1) (.Ok hi) ∧ result = .Ok none)
  | .Number x, .Null =>
    (∃ e, Endpoint left operation (RestatementView.value (stored x).1) (.Err e) ∧ result = .Err e) ∨
    (∃ lo, Endpoint left operation (RestatementView.value (stored x).1) (.Ok lo) ∧ result = .Ok none)
  | .Number _, _ | .Null, _ => result = .Err (mismatch last operation)
  | _, _ => result = .Err (mismatch left operation)

def _root_.Feelite.IntervalOpen.ReadsEndpoints (left _last : Span) (operation : Str) (a b : Value) : Prop :=
  match a, b with
  | .Number x, .Number y =>
    (IsNarrow x ∨ WideReads) ∧
    (∀ lo, IntervalEndpoints.Endpoint left operation (RestatementView.value (stored x).1) (.Ok lo) →
      IsNarrow y ∨ WideReads)
  | .Null, .Number y => IsNarrow y ∨ WideReads
  | .Number x, .Null => IsNarrow x ∨ WideReads
  | _, _ => True

theorem opened (text : Text) (ints : IntegerProjectionPremises.Contracts) (point : IterationSite)
    (last : Span) (operation : Str) (a b : Value) (kind : point.kind = .For)
    (reads : IntervalOpen.ReadsEndpoints point.source last operation a b) :
    ∃ result, open_iteration.with_labels point operation a (some (last, b)) = .ok result ∧
      Opened point.source last operation a b result := by
  cases a <;> cases b
  case Number.Number x y =>
    obtain ⟨readLeft, readRight⟩ := reads
    obtain ⟨left, projected, leftSpec⟩ := project text ints point.source operation x readLeft
    cases left with
    | Err e => exact ⟨.Err e, open_refused text point last operation x y e kind (.inl projected),
        .inl ⟨e, leftSpec, rfl⟩⟩
    | Ok lo =>
      obtain ⟨right, checked, rightSpec⟩ := project text ints last operation y (readRight lo leftSpec)
      cases right with
      | Err e => exact ⟨.Err e, open_refused text point last operation x y e kind
          (.inr (.inl ⟨lo, projected, checked⟩)), .inr (.inl ⟨lo, e, leftSpec, rightSpec, rfl⟩)⟩
      | Ok hi =>
        by_cases asc : lo.val ≤ hi.val
        · exact ⟨_, IntervalList.open_ascending point last operation x y lo hi _
            kind projected checked asc IntervalBuilder.initial,
            .inr (.inr ⟨lo, hi, leftSpec, rightSpec, .inr ⟨asc, rfl⟩⟩)⟩
        · exact ⟨_, open_refused text point last operation x y _ kind
            (.inr (.inr ⟨lo, hi, projected, checked, lt_of_not_ge asc, rfl⟩)),
            .inr (.inr ⟨lo, hi, leftSpec, rightSpec, .inl ⟨lt_of_not_ge asc, rfl⟩⟩)⟩
  case Null.Number y =>
    obtain ⟨right, checked, rightSpec⟩ := project text ints last operation y reads
    cases right <;>
      first
      | refine ⟨.Err _, ?_, .inl ⟨_, rightSpec, rfl⟩⟩
      | refine ⟨.Ok none, ?_, .inr ⟨_, rightSpec, rfl⟩⟩
    all_goals
      simp only [open_iteration.with_labels, open_iteration, endpoint_number, Std.uncurry_apply_pair,
        Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.map,
        open_iteration.closure_1.Insts.CoreOpsFunctionFnOnceTupleNumberResultI64EvaluationFailure.call_once,
        LinearIntervalExtract.core.option.OptionResult.transpose, checked,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
  case Number.Null x =>
    obtain ⟨left, checked, leftSpec⟩ := project text ints point.source operation x reads
    cases left <;>
      first
      | refine ⟨.Err _, ?_, .inl ⟨_, leftSpec, rfl⟩⟩
      | refine ⟨.Ok none, ?_, .inr ⟨_, leftSpec, rfl⟩⟩
    all_goals
      simp only [open_iteration.with_labels, open_iteration, endpoint_number, Std.uncurry_apply_pair,
        Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.map,
        open_iteration.closure.Insts.CoreOpsFunctionFnOnceTupleNumberResultI64EvaluationFailure.call_once,
        LinearIntervalExtract.core.option.OptionResult.transpose, checked,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
  all_goals
    refine ⟨_, ?_, rfl⟩
    unfold open_iteration.with_labels open_iteration
    simp only [endpoint_number, type_error text, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Std.bind_ok, Std.uncurry_apply_pair, bind_tc_ok,
      core.option.Option.map, LinearIntervalExtract.core.option.OptionResult.transpose]

end
end Feelite.IntervalEndpoints

namespace Feelite.IntervalOpen

open Aeneas Aeneas.Std
open OperandCall.value (Value)
open feelite.diagnostic (Span)
open LinearIntervalExtract.eval.linear (IterationSite)
open LinearIntervalExtract.eval.source_eval (open_iteration)

open RestatementView

def Checks.opened : Prop :=
  ∀ (_text : PowerDiagnostics.Text) (_ints : feelite.Feelite.IntegerProjectionPremises.Contracts) (point : IterationSite)
    (last : Span) (operation : Str) (a b : Value),
    point.kind = .For →
    ReadsEndpoints point.source last operation a b →
    ∃ result, open_iteration.with_labels point operation a (some (last, b)) = .ok result ∧
      IntervalEndpoints.Opened point.source last operation a b result


def Checks.openedFromWords : Prop :=
  ∀ (_text : PowerDiagnostics.Text) (_calls : IntegerBoundary.Calls) (point : IterationSite)
    (last : Span) (operation : Str) (a b : Value),
    point.kind = .For →
    ReadsEndpoints point.source last operation a b →
    ∃ result, open_iteration.with_labels point operation a (some (last, b)) = .ok result ∧
      IntervalEndpoints.Opened point.source last operation a b result

theorem opened : Checks.opened := IntervalEndpoints.opened

theorem openedFromWords : Checks.openedFromWords :=
  fun text calls => opened text (IntegerBoundary.contracts calls)

end Feelite.IntervalOpen

#print axioms Feelite.IntervalOpen.opened
#print axioms Feelite.IntervalOpen.openedFromWords
