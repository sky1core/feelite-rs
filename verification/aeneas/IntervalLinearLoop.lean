import IntervalBuilder
import IntervalLinearDispatch
import IntervalEndpoints
import ExactStack
import RestatementView
import NumberStorageProof

namespace Feelite.IntervalLoop

open Aeneas Aeneas.Std
open BoundarySpec (Number Span Outcome)
open OperandCall.value (Value)
open OutcomeCall.«syntax».ast (Expr)
open PowerBudgetExtract.eval.state (Evaluation)
open PowerBudgetExtract.evaluation_context (EvaluationContext)
open LinearIntervalExtract.eval.linear (LinearProgram)
open LinearIntervalExtract.eval.source_eval (evaluate)
open IntervalEndpoints (Endpoint permitted)
open IntervalInstructions (Failure)
open IntervalLiteralRun (StackAccess)
open IntervalBuilder (ResultValue limited)

noncomputable section

structure Library : Prop where
  stack : StackAccess
  scopes : let scope : LinearIntervalExtract.eval.linear.Scope := ⟨1#u32, .Local⟩
    LinearIntervalExtract.alloc.vec.Vec.pop alloc.alloc.Global (IntervalMachine.vector [scope]) =
      .ok (some scope, alloc.vec.Vec.new _)
  share : IntervalBuilder.Shared
  projection : ExactOperators.Projection
  firstDomain : ∀ a b : Option feelite.number.render_segments.DigitDomain,
    StackExtract.core.option.Option.or a b = .ok (a.or b)
  integers : feelite.Feelite.IntegerProjectionPremises.Contracts
  text : PowerDiagnostics.Text

structure Form (root : Expr) where
  left : Expr
  right : Expr
  body : Expr
  a : Number
  b : Number
  n : Number
  kind : root.kind = .Iteration .For (.mk left (some right)) body
  first : left.kind = .Number a
  last : right.kind = .Number b
  literal : body.kind = .Number n

abbrev Form.program (f : Form root) := IntervalLowering.program root f.left f.right f.a f.b f.n

variable {root : Expr}

def OpenFailure (f : Form root) (e : Failure) : Prop :=
  Endpoint f.left.span (toStr "for") (RestatementView.value (RestatementView.stored f.a).1) (.Err e) ∨
  (∃ lo, Endpoint f.left.span (toStr "for") (RestatementView.value (RestatementView.stored f.a).1) (.Ok lo) ∧
    Endpoint f.right.span (toStr "for") (RestatementView.value (RestatementView.stored f.b).1) (.Err e)) ∨
  (∃ lo hi, Endpoint f.left.span (toStr "for") (RestatementView.value (RestatementView.stored f.a).1) (.Ok lo) ∧
    Endpoint f.right.span (toStr "for") (RestatementView.value (RestatementView.stored f.b).1) (.Ok hi) ∧ hi.val < lo.val ∧
    e = IntervalEndpoints.reversed f.right.span (toStr "for"))

def Done (n : Number) (count : Nat) (span : Span) (r : Outcome Value) : Prop :=
  if count ≤ ModeLayout.capacity then
    ∃ v, ResultValue n count v ∧ r = .Ok v
  else r = .Err (limited span .Bytes)

def Exhausted (f : Form root) (r : Outcome Value) : Prop :=
  ∃ m site op, IntervalRun.AtRow f.program 0#u32 0#u32 (.Constant 2#u32) m site ∧
    site.operation.text f.program = .ok op ∧ r = .Err (IntervalInstructions.exhausted site op)

def SpanResult (f : Form root) (r : Outcome Value) : Prop :=
  (∃ e, OpenFailure f e ∧ r = .Err e) ∨
    ∃ lo hi, Endpoint f.left.span (toStr "for") (RestatementView.value (RestatementView.stored f.a).1) (.Ok lo) ∧
      Endpoint f.right.span (toStr "for") (RestatementView.value (RestatementView.stored f.b).1) (.Ok hi) ∧ lo.val ≤ hi.val ∧
      (Done f.n (IntervalCursor.remainingCount lo hi) root.span r ∨ Exhausted f r)

structure Calls : Prop where
  stack : StackAccess
  scopes : let scope : LinearIntervalExtract.eval.linear.Scope := ⟨1#u32, .Local⟩
    LinearIntervalExtract.alloc.vec.Vec.pop alloc.alloc.Global (IntervalMachine.vector [scope]) =
      .ok (some scope, alloc.vec.Vec.new _)
  share : IntervalBuilder.Shared
  projection : ExactOperators.Projection
  firstDomain : ∀ a b : Option feelite.number.render_segments.DigitDomain,
    StackExtract.core.option.Option.or a b = .ok (a.or b)
  integers : IntegerBoundary.Calls
  text : PowerDiagnostics.Text

def LeftAccepted (f : Form root) (lo : I64) : Prop :=
  Endpoint f.left.span (toStr "for") (RestatementView.value (RestatementView.stored f.a).1) (.Ok lo)

def Ascending (f : Form root) : Prop :=
  ∃ lo hi, LeftAccepted f lo ∧
    Endpoint f.right.span (toStr "for") (RestatementView.value (RestatementView.stored f.b).1) (.Ok hi) ∧ lo.val ≤ hi.val

def EndpointReads (f : Form root) : Prop :=
  (RestatementView.IsNarrow f.a ∨ RestatementView.WideReads) ∧
  (∀ lo, LeftAccepted f lo → RestatementView.IsNarrow f.b ∨ RestatementView.WideReads)

theorem lower (lib : Library) (f : Form root)
    (content : ∀ n ∈ [f.a, f.b, f.n], RestatementView.IsNarrow n ∨ RestatementView.WideCopyValue) :
    RestatementView.Run (RestatementView.NumberCloneReturns f.a ∧ RestatementView.NumberCloneReturns f.b ∧
      RestatementView.NumberCloneReturns f.n) (LinearProgram.lower root) (· = f.program) :=
  IntervalDispatch.beginFor.1 root f.left f.right f.body f.a f.b f.n f.kind f.first f.last f.literal
    lib.scopes content

theorem Library.size (lib : Library) : ModeLayout.Library :=
  ⟨lib.projection, fun _ => rfl, lib.firstDomain⟩

theorem rows (lib : Library) (f : Form root)
    (abs : BoundaryCallerPremises.UnsignedAbsPremise feelite.core.num.I64.unsigned_abs)
    (start : IntervalLiteralRun.CloneNumber f.a) (endValue : IntervalLiteralRun.CloneNumber f.b)
    (body : IntervalLiteralRun.CloneNumber f.n) (reads : RestatementView.IsNarrow f.n ∨ RestatementView.WideReads)
    (s : Evaluation)
    (check : EvaluationContext.is_cancelled s.context = .ok false)
    (lo hi : I64) (left : LinearIntervalExtract.eval.iteration_endpoint f.left.span (toStr "for") f.a = .ok (.Ok lo))
    (right : LinearIntervalExtract.eval.iteration_endpoint f.right.span (toStr "for") f.b = .ok (.Ok hi))
    (lower : permitted lo.val) (upper : permitted hi.val) (order : lo.val ≤ hi.val) :
    ∃ r, (Done f.n (IntervalCursor.remainingCount lo hi) root.span r ∨ Exhausted f r) ∧
      evaluate.answer s f.program = .ok (r, s) := by
  let count := IntervalCursor.remainingCount lo hi
  have positive : 0 < count := by
    change 0 < (hi.val - lo.val + 1).toNat
    omega
  obtain ⟨returned, builder, result, failure⟩ := IntervalBuilder.plan lib.size lib.share lib.text
    root.span f.n count 0 IntervalBuilder.empty (IntervalBuilder.initial_fill f.n) (Nat.zero_le _) positive reads
  let refused := fun e => count > ModeLayout.capacity ∧ e = limited root.span .Bytes
  have builder' : IntervalLiteralRun.Rows f.n root.span returned refused count IntervalBuilder.empty :=
    by simpa only [Nat.zero_add] using builder
  obtain ⟨r, ran, exec, stable⟩ := IntervalLiteralRun.evaluate_opened lib.stack
    start endValue body lib.text abs s check returned refused lo hi
    IntervalBuilder.empty left right order lower.1 upper.2 IntervalBuilder.initial builder'
  refine ⟨r, ?_, exec⟩
  cases ran with
  | complete =>
    have within : count ≤ ModeLayout.capacity := by
      by_contra beyond
      have null := failure (by simpa only [Nat.zero_add] using lt_of_not_ge beyond)
      obtain ⟨c, list⟩ := stable rfl
      rw [null] at list
      contradiction
    apply Or.inl
    change IntervalCursor.remainingCount lo hi ≤ ModeLayout.capacity at within
    rw [Done, ite_eq_left within]
    exact ⟨returned, by simpa only [Nat.zero_add] using result (by simpa only [Nat.zero_add] using within), rfl⟩
  | row_limit e limited =>
    apply Or.inl
    have beyond : ¬ IntervalCursor.remainingCount lo hi ≤ ModeLayout.capacity := not_le_of_gt limited.1
    rw [Done, ite_eq_right beyond, limited.2]
  | exhausted atMachine site op atSite spelling =>
    exact .inr ⟨atMachine, site, op, atSite, spelling, rfl⟩

def ExecutionReturns (f : Form root) (p : LinearProgram) : Prop :=
  ExactStack.constantReturns p.constants.val 0 ∧ ExactStack.constantReturns p.constants.val 1 ∧
    (Ascending f → ExactStack.constantReturns p.constants.val 2)

def ExecutionContent (f : Form root) : Prop :=
  (RestatementView.IsNarrow f.a ∨ RestatementView.WideCopyValue) ∧
  (RestatementView.IsNarrow f.b ∨ RestatementView.WideCopyValue) ∧
  (Ascending f → RestatementView.IsNarrow f.n ∨
    RestatementView.WideCopyValue ∧ RestatementView.WideReads) ∧ EndpointReads f

private theorem constantCopy (n : Number)
    (content : RestatementView.IsNarrow n ∨ RestatementView.WideCopyValue)
    (returns : RestatementView.NumberCloneReturns n) :
    IntervalLiteralRun.CloneNumber n := by
  cases n with
  | Narrow v => exact ExactStack.copy (.Narrow v)
  | Wide p =>
    have copied := ExactStack.copy (.Wide p) (content.resolve_left id)
    obtain ⟨v, returned⟩ := copied.2 returns
    exact returned.trans (congrArg Result.ok (copied.1 v returned))

theorem executeWithAbs (lib : Library) (f : Form root) (s : Evaluation)
    (abs : BoundaryCallerPremises.UnsignedAbsPremise feelite.core.num.I64.unsigned_abs)
    (check : EvaluationContext.is_cancelled s.context = .ok false)
    (content : ExecutionContent f)
    (start : RestatementView.NumberCloneReturns f.a) (endValue : RestatementView.NumberCloneReturns f.b)
    (body : Ascending f → RestatementView.NumberCloneReturns f.n)
    (bodyValue : Number) (bodySame : Ascending f → bodyValue = f.n) :
    ∃ r, SpanResult f r ∧
      evaluate.answer s (IntervalLowering.program root f.left f.right f.a f.b bodyValue) = .ok (r, s) := by
  rcases content with ⟨aCopy, bCopy, nReady, aRead, bRead⟩
  have copiedA := constantCopy f.a aCopy start
  have copiedB := constantCopy f.b bCopy endValue
  obtain ⟨a, first, aSpec⟩ := IntervalEndpoints.project lib.text lib.integers f.left.span (toStr "for") f.a aRead
  have stop (e : Failure) (why : OpenFailure f e)
      (refused : LinearIntervalExtract.eval.source_eval.open_iteration (IntervalLowering.point f.left f.right)
        (toStr "for") (.Number f.a) (some (f.right.span, .Number f.b)) = .ok (.Err e)) :
      ∃ r, SpanResult f r ∧
        evaluate.answer s (IntervalLowering.program root f.left f.right f.a f.b bodyValue) = .ok (r, s) :=
    ⟨.Err e, .inl ⟨e, why, rfl⟩,
      IntervalLiteralRun.evaluate_refused copiedA copiedB s e check refused⟩
  cases a with
  | Err e =>
    exact stop e (.inl aSpec) (IntervalEndpoints.open_refused lib.text _ _ _ _ _ _ rfl
      (.inl first))
  | Ok lo =>
    obtain ⟨b, last, bSpec⟩ := IntervalEndpoints.project lib.text lib.integers f.right.span (toStr "for") f.b (bRead lo aSpec)
    cases b with
    | Err e =>
      exact stop e (.inr (.inl ⟨lo, aSpec, bSpec⟩)) (IntervalEndpoints.open_refused lib.text _ _ _ _ _ _ rfl
        (.inr (.inl ⟨lo, first, last⟩)))
    | Ok hi =>
      by_cases order : lo.val ≤ hi.val
      · have ascending : Ascending f := ⟨lo, hi, aSpec, bSpec, order⟩
        have ready := nReady ascending
        obtain ⟨r, answer, run⟩ := rows lib f abs copiedA copiedB
          (constantCopy f.n (ready.imp_right And.left) (body ascending)) (ready.imp_right And.right)
          s check lo hi first last aSpec.2 bSpec.2 order
        exact ⟨r, .inr ⟨lo, hi, aSpec, bSpec, order, answer⟩, by simpa only [bodySame ascending] using run⟩
      · have descending := lt_of_not_ge order
        exact stop _ (.inr (.inr ⟨lo, hi, aSpec, bSpec, descending, rfl⟩))
          (IntervalEndpoints.open_refused lib.text _ _ _ _ _ _ rfl
            (.inr (.inr ⟨lo, hi, first, last, descending, rfl⟩)))

def Checks.program : Prop :=
  BoundaryCallerPremises.UnsignedAbsPremise feelite.core.num.I64.unsigned_abs →
  ∀ {root : Expr} (_lib : Library) (f : Form root) (s : Evaluation),
    EvaluationContext.is_cancelled s.context = .ok false →
    (∀ n ∈ [f.a, f.b, f.n], RestatementView.IsNarrow n ∨ RestatementView.WideCopyValue) →
    let returns := RestatementView.NumberCloneReturns f.a ∧ RestatementView.NumberCloneReturns f.b ∧
      RestatementView.NumberCloneReturns f.n
    RestatementView.Run returns (LinearProgram.lower root) (· = f.program) ∧
    ∀ p, LinearProgram.lower root = .ok p →
      ExecutionContent f → RestatementView.Run (ExecutionReturns f p) (evaluate.answer s p)
        (fun (r, next) => SpanResult f r ∧ next = s)

theorem cloneReturned (n : Number) {v : Number}
    (run : LinearIntervalExtract.number.Number.Insts.CoreCloneClone.clone n = .ok v) :
    RestatementView.NumberCloneReturns n := by
  cases n with
  | Narrow _ => trivial
  | Wide ptr =>
    simp only [LinearIntervalExtract.number.Number.Insts.CoreCloneClone.clone,
      LinearIntervalExtract.number.Repr.Insts.CoreCloneClone.clone,
      Std.bind_assoc, Std.bind_ok] at run
    obtain ⟨copied, returned, _⟩ := NumberStorageProof.bind_returned run
    exact ⟨copied, returned⟩

theorem loweredConstants (lib : Library) (f : Form root) {p : LinearProgram}
    (lowered : LinearProgram.lower root = .ok p) :
    ∃ a b n, LinearIntervalExtract.number.Number.Insts.CoreCloneClone.clone f.a = .ok a ∧
      LinearIntervalExtract.number.Number.Insts.CoreCloneClone.clone f.b = .ok b ∧
      LinearIntervalExtract.number.Number.Insts.CoreCloneClone.clone f.n = .ok n ∧
      p = IntervalLowering.program root f.left f.right a b n := by
  rw [IntervalLowering.literal_range_effect root f.left f.right f.body f.a f.b f.n
    f.kind f.first f.last f.literal lib.scopes] at lowered
  obtain ⟨a, ha, lowered⟩ := NumberStorageProof.bind_returned lowered
  obtain ⟨b, hb, lowered⟩ := NumberStorageProof.bind_returned lowered
  obtain ⟨n, hn, shape⟩ := NumberStorageProof.bind_returned lowered
  exact ⟨a, b, n, ha, hb, hn, (Result.ok_injective shape).symm⟩

theorem copiedValue (n : Number) {v : Number}
    (content : RestatementView.IsNarrow n ∨ RestatementView.WideCopyValue)
    (run : LinearIntervalExtract.number.Number.Insts.CoreCloneClone.clone n = .ok v) :
    v = n := by
  cases n with
  | Narrow n => exact Result.ok_injective (run.symm.trans (ExactStack.copy (.Narrow n)))
  | Wide ptr => exact (ExactStack.copy (.Wide ptr) (content.resolve_left id)).1 v run

theorem program : Checks.program := by
  intro abs root lib f s active content
  refine ⟨lower lib f content, ?_⟩
  intro p built ready
  obtain ⟨_, _, _, first, last, body, _⟩ := loweredConstants lib f built
  have same := (lower lib f content).1 p built
  rw [same]
  obtain ⟨r, spec, run⟩ := executeWithAbs lib f s abs active ready
    (cloneReturned f.a first) (cloneReturned f.b last) (fun _ => cloneReturned f.n body)
    f.n (fun _ => rfl)
  rw [run]
  exact ⟨fun _ h => (Result.ok_injective h).symm ▸ ⟨spec, rfl⟩, fun _ => ⟨_, rfl⟩⟩

def Checks.programFromWords : Prop :=
  BoundaryCallerPremises.UnsignedAbsPremise feelite.core.num.I64.unsigned_abs →
  ∀ {root : Expr} (_calls : Calls) (f : Form root) (s : Evaluation),
    EvaluationContext.is_cancelled s.context = .ok false →
    (∀ n ∈ [f.a, f.b, f.n], RestatementView.IsNarrow n ∨ RestatementView.WideCopyValue) →
    let returns := RestatementView.NumberCloneReturns f.a ∧ RestatementView.NumberCloneReturns f.b ∧
      RestatementView.NumberCloneReturns f.n
    RestatementView.Run returns (LinearProgram.lower root) (· = f.program) ∧
    ∀ p, LinearProgram.lower root = .ok p →
      ExecutionContent f → RestatementView.Run (ExecutionReturns f p) (evaluate.answer s p)
        (fun (r, next) => SpanResult f r ∧ next = s)

theorem Calls.library (c : Calls) : Library :=
  ⟨c.stack, c.scopes, c.share, c.projection, c.firstDomain, IntegerBoundary.contracts c.integers, c.text⟩

theorem programFromWords : Checks.programFromWords := by
  intro abs root calls
  exact program abs calls.library

end
end Feelite.IntervalLoop

#print axioms Feelite.IntervalLoop.program
#print axioms Feelite.IntervalLoop.programFromWords
