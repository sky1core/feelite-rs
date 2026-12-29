import IntervalLinearLoop
import ProgramInvalid
import RangeDiagnostic
import ProgramEvaluation

namespace Feelite.IntervalProgram

open Aeneas Aeneas.Std RestatementView
open PowerBudgetExtract.eval.state (Evaluation)
open LinearIntervalExtract.eval.source_eval (evaluate)
open BoundarySpec (Span Number Classified Failure)
open DecimalStorage (Fits)
open OperandCall.value (Value Collection)
open OutcomeCall.«syntax».ast (Expr)
open LinearIntervalExtract.eval.linear (LinearProgram)
open LinearIntervalExtract.iteration.iteration_output (Size)
open ProgramExtract.program (Program)
open ProgramExtract.evaluation_context (EvaluationContext CancellationSignal)
open ProgramProof
open IntervalLoop (Form Library OpenFailure ExecutionContent ExecutionReturns)
open IntervalBuilder (Owned)
open feelite.diagnostic (Diagnostic)

noncomputable section

variable {root : Expr}

def RefusedEndpoint (f : Form root) (span : Span) : Prop :=
  (span = f.left.span ∧ (RestatementView.value (stored f.a).1).den ≠ 1) ∨
  (span = f.left.span ∧ (RestatementView.value (stored f.a).1).den = 1 ∧ ¬ IntervalEndpoints.permitted (RestatementView.value (stored f.a).1).num) ∨
  (∃ lo, IntervalEndpoints.Endpoint f.left.span (toStr "for") (RestatementView.value (stored f.a).1) (.Ok lo) ∧
    span = f.right.span ∧ ((RestatementView.value (stored f.b).1).den ≠ 1 ∨
      ((RestatementView.value (stored f.b).1).den = 1 ∧ ¬ IntervalEndpoints.permitted (RestatementView.value (stored f.b).1).num) ∨
      ∃ hi, IntervalEndpoints.Endpoint f.right.span (toStr "for") (RestatementView.value (stored f.b).1) (.Ok hi) ∧ hi.val < lo.val))

theorem open_failure {f : Form root} {e : Failure} (failed : OpenFailure f e) :
    ∃ d, e = .SubsetStop d ∧ RefusedEndpoint f d.span ∧
      Reports d (toStr "for") d.source_id d.span (toStr "SUBSET_UNSUPPORTED") := by
  rcases failed with (⟨fractional, rfl⟩ | ⟨integer, wide, rfl⟩) |
    ⟨lo, left, ⟨fractional, rfl⟩ | ⟨integer, wide, rfl⟩⟩ | ⟨lo, hi, left, right, descending, rfl⟩
  all_goals refine ⟨_, rfl, ?_, Reports.of_borrowed rfl⟩
  · exact .inl ⟨rfl, fractional⟩
  · exact .inr (.inl ⟨rfl, integer, wide⟩)
  · exact .inr (.inr ⟨lo, left, rfl, .inl fractional⟩)
  · exact .inr (.inr ⟨lo, left, rfl, .inr (.inl ⟨integer, wide⟩)⟩)
  · exact .inr (.inr ⟨lo, left, rfl, .inr (.inr ⟨hi, right, descending⟩)⟩)

def Answer (f : Form root) (id : Label) (accepted : Collection Value → Prop)
    (invalid tooLarge fault : Diagnostic → Prop) : Prop :=
  (∃ span, RefusedEndpoint f span ∧
    ∃ d, Reports d (toStr "for") id span (toStr "SUBSET_UNSUPPORTED") ∧ invalid d) ∨
  ∃ lo hi, IntervalEndpoints.Endpoint f.left.span (toStr "for") (RestatementView.value (stored f.a).1) (.Ok lo) ∧
    IntervalEndpoints.Endpoint f.right.span (toStr "for") (RestatementView.value (stored f.b).1) (.Ok hi) ∧ lo.val ≤ hi.val ∧
    let count := IntervalCursor.remainingCount lo hi
    (if count ≤ ModeLayout.capacity then
      (Fits 38 (RestatementView.value (stored f.n).1) → ∃ (xs : alloc.vec.Vec Value) (sz : Size) (c : Collection Value),
        xs.val = List.replicate count (.Number f.n) ∧ Owned xs sz c ∧ accepted c) ∧
      (¬ Fits 38 (RestatementView.value (stored f.n).1) →
        ∃ d, OutsideRange (RestatementView.value (stored f.n).1) d (toStr "for") id root.span ∧ tooLarge d)
    else
      ∃ d, Reports d (toStr "for") id root.span (toStr "RESOURCE_LIMIT") ∧ fault d) ∨
    (∃ m site op, IntervalRun.AtRow f.program 0#u32 0#u32 (.Constant 2#u32) m site ∧
      site.operation.text f.program = .ok op ∧
      ∃ d, Reports d op id site.span (toStr "RESOURCE_LIMIT") ∧ fault d)

def Full (f : Form root) (p : Program) (id : Label) (out : ProgramProof.Returned) : Prop :=
  Answer f id
    (fun c => Run (ExecutionReturns f p.program) out (· = (.Ok (.Value (.List c)))))
    (fun d => Run (ExecutionReturns f p.program) out (· = (.Ok (.Invalid noWarnings d))))
    (fun d => Run (ExecutionReturns f p.program) out (· = (.Ok (.NullWithError d))))
    (fun d => Run (ExecutionReturns f p.program) out (· = (.Err (.Diagnostic d))))

theorem published (projection : ExactOperators.Projection) (n : Number) (span : Span)
    (xs : alloc.vec.Vec Value) (sz : Size) (c : Collection Value)
    (cache : sz.layout.numeric_domain = ModeLayout.error n) (own : Owned xs sz c)
    (reads : WideReads ∨ IsNarrow n) :
    PublicationExtract.eval.publication.validate (.List c) span (toStr "for") =
      PublicationExtract.eval.publication.validate (.Number n) span (toStr "for") := by
  have same : PublicationExtract.value.Value.numeric_domain (.List c) =
      PublicationExtract.value.Value.numeric_domain (.Number n) := by
    unfold Owned at own
    have read : n.public_domain = .ok (stored n).2 := by
      cases n with
      | Narrow n =>
        rcases n with ⟨flags, _, _⟩
        cases flags <;> rfl
      | Wide ptr =>
        have access := reads.resolve_right id
        change Std.bind (RestatementView.deref ptr) (fun w => .ok w.public_domain) = _
        rw [access ptr, Std.bind_ok]
        rfl
    cases h : (stored n).2 <;>
      simp only [PublicationExtract.value.Value.numeric_domain, PublicationExtract.value.Collection.layout,
        own, Std.bind_ok, cache, ModeLayout.error, read, h,
        projection.1, projection.2]
  unfold PublicationExtract.eval.publication.validate
  rw [same]

private theorem runOfEq {α : Type} {returns : Prop} {m : Result α} {a : α}
    (h : m = .ok a) : Run returns m (· = a) :=
  ⟨fun _ hr => Result.ok_injective (hr.symm.trans h), fun _ => ⟨_, h⟩⟩

def Both (p : Program) (i : Inputs p) (f : Form root) : Prop :=
  Answer f i.source.source_id
    (fun c => Run (ExecutionReturns f p.program) (Program.evaluate p) (· = (.Ok (.Value (.List c)))) ∧
      Run (ExecutionReturns f p.program) (Program.evaluate_value p) (· = (.Ok (.List c))))
    (fun d => Run (ExecutionReturns f p.program) (Program.evaluate p) (· = (.Ok (.Invalid noWarnings d))) ∧
      Run (ExecutionReturns f p.program) (Program.evaluate_value p) (· = (.Err (.Diagnostic d))))
    (fun d => Run (ExecutionReturns f p.program) (Program.evaluate p) (· = (.Ok (.NullWithError d))) ∧
      Run (ExecutionReturns f p.program) (Program.evaluate_value p) (· = (.Err (.Diagnostic d))))
    (fun d => Run (ExecutionReturns f p.program) (Program.evaluate p) (· = (.Err (.Diagnostic d))) ∧
      Run (ExecutionReturns f p.program) (Program.evaluate_value p) (· = (.Err (.Runtime (.Diagnostic d)))))

theorem returned_rows (lib : Library) (p : Program) (i : Inputs p) (empty : EmptyMap p)
    (ctx : EvaluationContext) (f : Form root) (compiled : LinearProgram.lower root = .ok p.program)
    (abs : BoundaryCallerPremises.UnsignedAbsPremise feelite.core.num.I64.unsigned_abs)
    (take : ProgramTake) (classified : Classified (stored f.n))
    (poll : EvaluationContext.is_cancelled ctx = .ok false) (execution : ExecutionContent f) :
    Full f p i.source.source_id (Program.evaluate_with_context p none ctx) := by
  have rational : BoundarySpec.value (stored f.n) = RestatementView.value (stored f.n).1 := by
    rw [BoundarySpec.value, BoundaryCommon.valueOf_eq]
    unfold RestatementView.value RestatementView.coefficientValue PublicClassificationSpec.coefficientValue
    cases (stored f.n).1.negative <;> simp
  obtain ⟨units, cost⟩ := units
  let s := start i ctx units
  have quiet : (start i ctx units).warnings = noWarnings := rfl
  obtain ⟨a, b, n, ha, hb, hn, built⟩ := IntervalLoop.loweredConstants lib f compiled
  have ha' := IntervalLoop.copiedValue f.a execution.1 ha
  have hb' := IntervalLoop.copiedValue f.b execution.2.1 hb
  subst a
  subst b
  have bodySame (ascending : IntervalLoop.Ascending f) : n = f.n :=
    IntervalLoop.copiedValue f.n ((execution.2.2.1 ascending).imp_right And.left) hn
  obtain ⟨r, answer, run⟩ := IntervalLoop.executeWithAbs lib f s abs poll execution
    (IntervalLoop.cloneReturned f.a ha) (IntervalLoop.cloneReturned f.b hb)
    (fun _ => IntervalLoop.cloneReturned f.n hn) n bodySame
  rw [← built] at run
  dsimp only [s] at run
  have span : p.program.origin.span = root.span := by rw [built]; rfl
  have op : p.program.origin.operation.text p.program = .ok (toStr "for") := by rw [built]; rfl
  have exposed := returned take p i ctx units cost
  rcases answer with ⟨e, bad, rfl⟩ | ⟨lo, hi, goodLeft, goodRight, ascending, outcome⟩
  · obtain ⟨d, rfl, refused, fields⟩ := open_failure bad
    have out := returned_invalid take p i ctx units cost empty d (by
      simp only [OutcomeCall.eval.evaluate_host_aware_from_state, OutcomeCall.eval.source_eval.evaluate.answer, run,
        Std.bind_ok, Std.uncurry_apply_pair, OutcomeCall.core.result.Result.and_then, quiet])
    exact .inl ⟨d.span, refused, mark i.source.source_id d, fields.with_source i.source.source_id, runOfEq out⟩
  · have ready := execution.2.2.1 ⟨lo, hi, goodLeft, goodRight, ascending⟩
    have reads : WideReads ∨ IsNarrow f.n := (ready.imp_right And.right).symm
    refine .inr ⟨lo, hi, goodLeft, goodRight, ascending, ?_⟩
    rcases outcome with done | ⟨m, site, spelling, atSite, label, rfl⟩
    · unfold IntervalLoop.Done at done
      apply Or.inl
      split at done
      next within =>
        rw [ite_eq_left within]
        obtain ⟨v, ⟨xs, sz, c, elements, cache, owns, rfl⟩, rfl⟩ := done
        have result := ExactOperators.publish lib.size.project lib.text root.span (toStr "for") f.n
          (q := RestatementView.value (stored f.n).1) ⟨rational, classified⟩ reads
        rw [← published lib.size.project f.n _ xs sz c cache owns reads] at result
        constructor
        · intro fits
          refine ⟨xs, sz, c, elements, owns, runOfEq (exposed.1 _ ?_)⟩
          simp only [OutcomeCall.eval.evaluate_host_aware_from_state, OutcomeCall.eval.source_eval.evaluate.answer, run,
            Std.bind_ok, Std.uncurry_apply_pair, OutcomeCall.core.result.Result.and_then,
            OutcomeCall.eval.evaluate_host_aware.closure_4.Insts.CoreOpsFunctionFnOnceTupleValueResultValueEvaluationFailure.call_once,
            op, span, OutcomeCall.eval.publication.validate, result.1 fits, core.result.Result.map,
            OutcomeCall.eval.evaluate_host_aware.closure_4.closure.Insts.CoreOpsFunctionFnOnceTupleTupleValue.call_once,
            bind_tc_ok, alloc.vec.Vec.is_empty]
          rfl
        · intro outside
          obtain ⟨why, _, allowed, fail⟩ := ExactStack.explanation lib.size.project lib.text root.span
            (toStr "for") f.n (RestatementView.value (stored f.n).1) ⟨rational, classified⟩ outside reads
          rw [← published lib.size.project f.n _ xs sz c cache owns reads] at fail
          let d : Diagnostic := ⟨root.span, .Borrowed (toStr "NUMBER_OVERFLOW"), toStr "for",
            ExactStack.reason why, none, toStr "DMN-1.6/numeric-semantics"⟩
          refine ⟨mark i.source.source_id d, ⟨why, allowed, Reports.range ⟨rfl, rfl, rfl, rfl⟩ rfl⟩,
            runOfEq (exposed.2.1 d ?_)⟩
          simp only [OutcomeCall.eval.evaluate_host_aware_from_state, OutcomeCall.eval.source_eval.evaluate.answer, run,
            Std.bind_ok, Std.uncurry_apply_pair, OutcomeCall.core.result.Result.and_then,
            OutcomeCall.eval.evaluate_host_aware.closure_4.Insts.CoreOpsFunctionFnOnceTupleValueResultValueEvaluationFailure.call_once,
            op, span, OutcomeCall.eval.publication.validate, fail, core.result.Result.map, ExactStack.rejection, PowerDiagnostics.numeric,
            OutcomeCall.eval.semantic_outcome, quiet, alloc.vec.Vec.is_empty, show noWarnings.length = 0 from rfl, decide_true, ↓reduceIte]
          rfl
      next beyond =>
        rw [ite_eq_right beyond]
        rw [done] at run
        have error := exposed.2.2.1 _ (by
          simp only [OutcomeCall.eval.evaluate_host_aware_from_state, OutcomeCall.eval.source_eval.evaluate.answer, run,
          Std.bind_ok, Std.uncurry_apply_pair, OutcomeCall.core.result.Result.and_then, IntervalBuilder.limited,
            core.convert.IntoFrom.into, OutcomeCall.outcome.RuntimeFailure.Insts.CoreConvertFromDiagnostic.from]
          rfl)
        exact ⟨_, Reports.of_borrowed rfl, runOfEq error⟩

    · have error := exposed.2.2.1 _ (by
        simp only [OutcomeCall.eval.evaluate_host_aware_from_state, OutcomeCall.eval.source_eval.evaluate.answer, run,
          Std.bind_ok, Std.uncurry_apply_pair, OutcomeCall.core.result.Result.and_then, IntervalInstructions.exhausted,
          core.convert.IntoFrom.into, OutcomeCall.outcome.RuntimeFailure.Insts.CoreConvertFromDiagnostic.from]
        rfl)
      exact .inr ⟨m, site, spelling, atSite, label, _, Reports.of_borrowed rfl, runOfEq error⟩


def Checks.context : Prop :=
  ProgramTake →
  BoundaryCallerPremises.UnsignedAbsPremise feelite.core.num.I64.unsigned_abs →
  ∀ {root : Expr} (_lib : Library) (p : Program) (i : Inputs p), EmptyMap p →
    ∀ (ctx : EvaluationContext) (f : Form root), LinearProgram.lower root = .ok p.program →
    ∀ (reply : Bool), Classified (stored f.n) → EvaluationContext.is_cancelled ctx = .ok reply →
    let out := Program.evaluate_with_context p none ctx
    match reply with
    | false => ExecutionContent f → Full f p i.source.source_id out
    | true => out = .ok (.Err .Cancelled)

theorem context : Checks.context := by
  intro take abs root lib p i empty ctx f compiled reply classified poll
  cases reply with
  | false => exact returned_rows lib p i empty ctx f compiled abs take classified poll
  | true =>
    obtain ⟨units, cost⟩ := units
    obtain ⟨a, b, n, _, _, _, code⟩ := IntervalLoop.loweredConstants lib f compiled
    have ran := IntervalLiteralRun.evaluate_cancelled
      (root := root) (l := f.left) (r := f.right) (a := a) (b := b) (n := n)
      (start i ctx units) poll
    apply (returned take p i ctx units cost).2.2.2
    simp only [OutcomeCall.eval.evaluate_host_aware_from_state, OutcomeCall.eval.source_eval.evaluate.answer, code, ran,
      Std.bind_ok, Std.uncurry_apply_pair, OutcomeCall.core.result.Result.and_then]

def Checks.basic : Prop :=
  ProgramTake →
  BoundaryCallerPremises.UnsignedAbsPremise feelite.core.num.I64.unsigned_abs →
  ∀ {root : Expr}, Library → Unset → Viewed (none : Option CancellationSignal) →
    (∃ a, DefaultStorage = .ok a) → ∀ (p : Program) (i : Inputs p), EmptyMap p →
    ∀ (f : Form root), LinearProgram.lower root = .ok p.program → Classified (stored f.n) → ExecutionContent f → Both p i f

private theorem projectRun {returns : Prop} {p : Program}
    {reply : core.result.Result ProgramExtract.outcome.EvaluationOutcome feelite.outcome.RuntimeFailure}
    {value : core.result.Result Value ProgramExtract.outcome.ValueEvaluationError}
    (full : Run returns (Program.evaluate p) (· = reply))
    (projection : Program.evaluate p = .ok reply → Program.evaluate_value p = .ok value) :
    Run returns (Program.evaluate_value p) (· = value) := by
  constructor
  · intro v returned
    have bound := returned
    rw [Program.evaluate_value] at bound
    obtain ⟨r, run, _⟩ := NumberStorageProof.bind_returned bound
    have same := full.1 _ run
    exact Result.ok_injective (returned.symm.trans (projection (same ▸ run)))
  · intro required
    obtain ⟨r, run⟩ := full.2 required
    exact ⟨_, projection (full.1 _ run ▸ run)⟩

theorem basic : Checks.basic := by
  intro take abs root lib unset view heap p i empty f compiled classified execution
  obtain ⟨ctx, made, _, checked⟩ := fresh unset view heap
  have main : Full f p i.source.source_id (Program.evaluate p) := by
    simp only [Program.evaluate, made, Std.bind_ok]
    exact context take abs lib p i empty ctx f compiled false classified checked execution
  have how := value_only p
  unfold Full Answer at main
  unfold Both Answer
  rcases main with ⟨span, bad, d, fields, result⟩ | ⟨lo, hi, left, right, ascending, out⟩
  · exact Or.inl ⟨span, bad, d, fields, result, projectRun result (invalid_value p d)⟩
  · refine Or.inr ⟨lo, hi, left, right, ascending, ?_⟩
    rcases out with out | ⟨m, site, op, atSite, label, d, fields, failed⟩
    · apply Or.inl
      split at out <;> rename_i within
      · rw [ite_eq_left within]
        constructor
        · intro fits
          obtain ⟨xs, sz, c, rows, owner, published⟩ := out.1 fits
          exact ⟨xs, sz, c, rows, owner, published, projectRun published (how.1 _)⟩
        · intro large
          obtain ⟨d, fields, err⟩ := out.2 large
          exact ⟨d, fields, err, projectRun err (how.2.1 d)⟩
      · rw [ite_eq_right within]
        obtain ⟨d, size, failed⟩ := out
        exact ⟨d, size, failed, projectRun failed (how.2.2 _)⟩
    · exact Or.inr ⟨m, site, op, atSite, label, d, fields, failed, projectRun failed (how.2.2 _)⟩

def Checks.contextFromWords : Prop :=
  ProgramTake →
  BoundaryCallerPremises.UnsignedAbsPremise feelite.core.num.I64.unsigned_abs →
  ∀ {root : Expr} (_calls : IntervalLoop.Calls) (p : Program) (i : Inputs p), EmptyMap p →
    ∀ (ctx : EvaluationContext) (f : Form root), LinearProgram.lower root = .ok p.program →
    ∀ (reply : Bool), Classified (stored f.n) → EvaluationContext.is_cancelled ctx = .ok reply →
    let out := Program.evaluate_with_context p none ctx
    match reply with
    | false => ExecutionContent f → Full f p i.source.source_id out
    | true => out = .ok (.Err .Cancelled)

theorem contextFromWords : Checks.contextFromWords := by
  intro take abs root calls
  exact context take abs calls.library

def Checks.basicFromWords : Prop :=
  ProgramTake →
  BoundaryCallerPremises.UnsignedAbsPremise feelite.core.num.I64.unsigned_abs →
  ∀ {root : Expr}, IntervalLoop.Calls → Unset → Viewed (none : Option CancellationSignal) →
    (∃ a, DefaultStorage = .ok a) → ∀ (p : Program) (i : Inputs p), EmptyMap p →
    ∀ (f : Form root), LinearProgram.lower root = .ok p.program → Classified (stored f.n) → ExecutionContent f → Both p i f

theorem basicFromWords : Checks.basicFromWords := by
  intro take abs root calls
  exact basic take abs calls.library

end
end Feelite.IntervalProgram

#print axioms Feelite.IntervalProgram.context
#print axioms Feelite.IntervalProgram.basic
#print axioms Feelite.IntervalProgram.contextFromWords
#print axioms Feelite.IntervalProgram.basicFromWords
