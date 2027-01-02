import AggregateRun
import ProgramSource
import StackDelivery
import RangeDiagnostic

namespace Feelite.AggregatePublic

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage
open RestatementView (stored WideReads IsNarrow)
open OperandCall.value (Value)
open OutcomeCall.«syntax».ast (Expr)
open OutcomeCall.«syntax».names (Builtin)
open PowerBudgetExtract (Polls)
open PowerBudgetExtract.eval.state (Evaluation)
open PowerDiagnostics (Text numeric)
open ExactOperators (Projection)
open ProgramExtract
open program (Program)
open environment (EvaluationLimits)
open evaluation_context (EvaluationContext)
open LinearAggregateExtract.eval.source_eval (evaluate)
open LinearAggregateExtract.eval.linear (LinearProgram)
open LinearAggregateExtract.eval (eval_builtin_values)
open ProgramProof
open CallLowering
open CallInstructions (oneArgument twoArguments)
open AggregateRun

noncomputable section

def firstReply (x y z : Bool) : Bool := x || y || z

theorem firstReply_fixed (reply : Bool) : firstReply reply reply reply = reply := by
  cases reply <;> rfl

theorem firstReply_fixed_one (reply : Bool) : firstReply reply reply false = reply := by
  cases reply <;> rfl

theorem observe_one (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) (lib : Library)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (limits : EvaluationLimits)
    (root child : Expr) (fn : Builtin) (a : Number)
    (afterLoad afterCall : Usize)
    (loadPaid : limits.steps.val = afterLoad.val + 1)
    (callPaid : afterLoad.val = afterCall.val + 1)
    (compiled : LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program)
    (shape : root.kind = .Builtin fn (unaryArgs child)) (arg : child.kind = .Number a)
    (polls : Polls) (x y : Bool)
    (first : polls 0#u32 ctx = .ok x) (second : x = false → polls 1#u32 ctx = .ok y)
    (outcome : Outcome Value) (next : Evaluation)
    (body : x = false → y = false →
      eval_builtin_values (start i ctx limits) root.span fn (builtinName fn) ⟨oneArgument (.Number a), 4#u8, none⟩ =
        .ok (outcome, next)) :
    evaluate.answer.observed polls (start i ctx limits) p.program limits.steps =
      if x || y then Cancelled (start i ctx limits) else .ok (outcome, next) := by
  let s := start i ctx limits
  have linked := compiled_run compiled (fun program => evaluate.answer.observed polls s program limits.steps)
  have lowered := lower_builtin_one borrowed cloned lib root child fn a shape arg
  have model := Result.ok_injective (compiled.symm.trans lowered)
  cases x with
  | true =>
    simp only [Bool.true_or, ↓reduceIte]
    rw [model]
    exact cancel_one lib polls s limits.steps root child fn a (.inl first)
  | false =>
    cases y with
    | true =>
      simp only [Bool.false_or, ↓reduceIte]
      rw [model]
      exact cancel_one lib polls s limits.steps root child fn a (.inr ⟨afterLoad, loadPaid, first, second rfl⟩)
    | false =>
      simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      rw [← linked]
      exact CallExecution.run_builtin_one borrowed cloned rangeClone asRef lib root child fn a shape arg s next limits.steps _ _ outcome
        (admitted polls 0#u32 s limits.steps afterLoad loadPaid first)
        (admitted polls 1#u32 s afterLoad afterCall callPaid (second rfl))
        (body rfl rfl)

theorem observe_two (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) (lib : Library)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (limits : EvaluationLimits)
    (root left right : Expr) (fn : Builtin) (a b : Number)
    (afterLeft afterRight afterCall : Usize)
    (leftPaid : limits.steps.val = afterLeft.val + 1)
    (rightPaid : afterLeft.val = afterRight.val + 1)
    (callPaid : afterRight.val = afterCall.val + 1)
    (compiled : LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program)
    (shape : root.kind = .Builtin fn (binaryArgs left right))
    (lhs : left.kind = .Number a) (rhs : right.kind = .Number b)
    (polls : Polls) (x y z : Bool)
    (first : polls 0#u32 ctx = .ok x) (second : x = false → polls 1#u32 ctx = .ok y)
    (third : x = false → y = false → polls 2#u32 ctx = .ok z)
    (outcome : Outcome Value) (next : Evaluation)
    (body : x = false → y = false → z = false →
      eval_builtin_values (start i ctx limits) root.span fn (builtinName fn)
        ⟨twoArguments (.Number a) (.Number b), 4#u8, none⟩ = .ok (outcome, next)) :
    evaluate.answer.observed polls (start i ctx limits) p.program limits.steps =
      if x || y || z then Cancelled (start i ctx limits) else .ok (outcome, next) := by
  let s := start i ctx limits
  have linked := compiled_run compiled (fun program => evaluate.answer.observed polls s program limits.steps)
  have lowered := lower_builtin_two borrowed cloned lib root left right fn a b shape lhs rhs
  have model := Result.ok_injective (compiled.symm.trans lowered)
  cases x with
  | true =>
    simp only [Bool.true_or, ↓reduceIte]
    rw [model]
    exact cancel_two lib polls s limits.steps root left right fn a b (.inl first)
  | false =>
    cases y with
    | true =>
      simp only [Bool.false_or, Bool.true_or, ↓reduceIte]
      rw [model]
      exact cancel_two lib polls s limits.steps root left right fn a b (.inr ⟨afterLeft, leftPaid, first, .inl (second rfl)⟩)
    | false =>
      cases z with
      | true =>
        simp only [Bool.false_or, ↓reduceIte]
        rw [model]
        exact cancel_two lib polls s limits.steps root left right fn a b
          (.inr ⟨afterLeft, leftPaid, first, .inr ⟨afterRight, rightPaid, second rfl, third rfl rfl⟩⟩)
      | false =>
        simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        rw [← linked]
        exact CallExecution.run_builtin_two borrowed cloned rangeClone asRef lib root left right fn a b shape lhs rhs s next limits.steps _ _ _ outcome
          (admitted polls 0#u32 s limits.steps afterLeft leftPaid first)
          (admitted polls 1#u32 s afterLeft afterRight rightPaid (second rfl))
          (admitted polls 2#u32 s afterRight afterCall callPaid (third rfl rfl))
          (body rfl rfl rfl)

theorem cancelled {p : Program} {i : Inputs p} {ctx : EvaluationContext} {polls : Polls}
    {limits : EvaluationLimits} (take : ProgramTake) (cost : limitsOf p.environment = .ok limits)
    (run : evaluate.answer.observed polls (start i ctx limits) p.program limits.steps = Cancelled (start i ctx limits)) :
    Program.evaluate_with_context.observed polls p none ctx = .ok (.Err .Cancelled) :=
  (returned take polls p i ctx limits cost).2.2.2 (StackDelivery.stopped run)

theorem accepted {p : Program} {i : Inputs p} {ctx : EvaluationContext} {polls : Polls}
    {limits : EvaluationLimits} {next : Evaluation} {v : Value} {op : Str}
    (take : ProgramTake) (cost : limitsOf p.environment = .ok limits)
    (run : evaluate.answer.observed polls (start i ctx limits) p.program limits.steps = .ok (.Ok v, next))
    (clean : next.warnings.val = [])
    (origin : p.program.origin.operation.text p.program = .ok op)
    (valid : OutcomeCall.eval.publication.validate v p.program.origin.span op = .ok (.Ok ())) :
    Program.evaluate_with_context.observed polls p none ctx = .ok (.Ok (.Value v)) := by
  apply (returned take polls p i ctx limits cost).1
  simpa only [StackDelivery.success, clean, List.length_nil, ↓reduceIte] using
    (StackDelivery.accepted origin run valid).1

theorem diagnostic {p : Program} {i : Inputs p} {ctx : EvaluationContext} {polls : Polls}
    {limits : EvaluationLimits} {next : Evaluation} {d : feelite.diagnostic.Diagnostic}
    (take : ProgramTake) (config : limitsOf p.environment = .ok limits)
    (run : evaluate.answer.observed polls (start i ctx limits) p.program limits.steps =
      .ok (.Err (.Failure d), next)) :
    Program.evaluate_with_context.observed polls p none ctx =
      .ok (.Err (.Diagnostic (mark i.source.source_id d))) :=
  (returned take polls p i ctx limits config).2.2.1 d (StackDelivery.diagnostic run)

theorem refused_one (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (lib : Library) (take : ProgramTake) (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (limits : EvaluationLimits) (config : limitsOf p.environment = .ok limits)
    (root child : Expr) (fn : Builtin) (a : Number) (polls : Polls)
    (compiled : LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program)
    (shape : root.kind = .Builtin fn (unaryArgs child)) (arg : child.kind = .Number a)
    (d : feelite.diagnostic.Diagnostic)
    (refusal : RefusesOne polls (start i ctx limits) limits.steps root child fn a (.Failure d)) :
    Program.evaluate_with_context.observed polls p none ctx =
      .ok (.Err (.Diagnostic (mark i.source.source_id d))) := by
  have lowered := lower_builtin_one borrowed cloned lib root child fn a shape arg
  have model := Result.ok_injective (compiled.symm.trans lowered)
  exact diagnostic take config (model ▸ refuse_one lib polls (start i ctx limits) limits.steps root child fn a _ refusal)

theorem refused_two (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (lib : Library) (take : ProgramTake) (p : Program) (i : Inputs p) (ctx : EvaluationContext)
    (limits : EvaluationLimits) (config : limitsOf p.environment = .ok limits)
    (root left right : Expr) (fn : Builtin) (a b : Number) (polls : Polls)
    (compiled : LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program)
    (shape : root.kind = .Builtin fn (binaryArgs left right))
    (lhs : left.kind = .Number a) (rhs : right.kind = .Number b)
    (d : feelite.diagnostic.Diagnostic)
    (refusal : RefusesTwo polls (start i ctx limits) limits.steps root left right fn a b (.Failure d)) :
    Program.evaluate_with_context.observed polls p none ctx =
      .ok (.Err (.Diagnostic (mark i.source.source_id d))) := by
  have lowered := lower_builtin_two borrowed cloned lib root left right fn a b shape lhs rhs
  have model := Result.ok_injective (compiled.symm.trans lowered)
  exact diagnostic take config (model ▸ refuse_two lib polls (start i ctx limits) limits.steps root left right fn a b _ refusal)

theorem semantic_stop {p : Program} {i : Inputs p} {ctx : EvaluationContext} {polls : Polls}
    {limits : EvaluationLimits} {next : Evaluation} {d : feelite.diagnostic.Diagnostic}
    (take : ProgramTake) (cost : limitsOf p.environment = .ok limits)
    (clean : next.warnings.val = [])
    (reports : StackDelivery.reports next.warnings
      (OutcomeCall.eval.evaluate_host_aware_from_state.observed polls (start i ctx limits) p.program limits.steps) (.SemanticStop d)) :
    Program.evaluate_with_context.observed polls p none ctx =
      .ok (.Ok (.NullWithError (mark i.source.source_id d))) := by
  apply (returned take polls p i ctx limits cost).2.1
  simpa only [OutcomeDelivery.withError, clean, List.length_nil, ↓reduceIte] using reports.1

theorem publish_number {p : Program} {i : Inputs p} {ctx : EvaluationContext} {polls : Polls}
    {limits : EvaluationLimits} {next : Evaluation} {n : Number} {op : Str} {q : ℚ}
    (take : ProgramTake) (cost : limitsOf p.environment = .ok limits)
    (run : evaluate.answer.observed polls (start i ctx limits) p.program limits.steps = .ok (.Ok (.Number n), next))
    (clean : next.warnings.val = [])
    (origin : p.program.origin.operation.text p.program = .ok op)
    (text : Text) (projection : Projection) (holds : Holds (stored n) q)
    (reads : WideReads ∨ IsNarrow n) :
    let out := Program.evaluate_with_context.observed polls p none ctx
    (Fits 38 q → (stored n).2 = .Ok () ∧ out = .ok (.Ok (.Value (.Number n)))) ∧
    (¬ Fits 38 q → ∃ d, OutsideRange q d op i.source.source_id p.program.origin.span ∧
      out = .ok (.Ok (.NullWithError d))) := by
  constructor
  · intro fit
    refine ⟨(ExactStack.classifies holds).mpr fit, ?_⟩
    exact accepted take cost run clean origin
      ((ExactOperators.publish projection text p.program.origin.span op n holds reads).1 fit)
  · intro large
    obtain ⟨why, _, allowed, refused⟩ :=
      ExactStack.explanation projection text p.program.origin.span op n q holds large reads
    have out := semantic_stop take cost clean (StackDelivery.refused origin run refused)
    exact ⟨_, ⟨why, allowed, (Reports.of_borrowed rfl).range rfl⟩, out⟩

end
end Feelite.AggregatePublic
