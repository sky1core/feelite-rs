import ScalarRun
import ScalarCallBindings
import ProgramSource
import StackDelivery
import ScalarRound

namespace Feelite.ScalarEvaluation

open Aeneas Aeneas.Std BoundarySpec
open ProgramExtract.program (Program)
open ProgramExtract.environment (EvaluationLimits)
open ProgramExtract.evaluation_context (EvaluationContext)
open ProgramProof
open PowerBudgetExtract (Poll Polls)
open PowerBudgetExtract.eval.state (Evaluation)
open OperandCall.value (Value)
open OutcomeCall.«syntax».ast (Expr)
open OutcomeCall.«syntax».names (Builtin ScalarBuiltin)
open LinearScalarExtract.eval.linear (LinearProgram)
open LinearScalarExtract.eval.source_eval (evaluate)
open LinearScalarExtract.eval.state (StepBudget)
open ScheduledCallInstructions ScheduledCallExecution
open CallLowering (Library builtinOne builtinSite builtinName lower_builtin_one unaryArgs copy site)
open ScalarFrames (Prepared)
open feelite.diagnostic (Diagnostic)
open private limitDiagnostic limit_diagnostic from ScalarRun

noncomputable section

def firstReply (x y z : Bool) : Bool := if x then true else if y then true else z

theorem admitted (poll : Poll) (s : Evaluation) (b : StepBudget)
    (reply : poll s.context = .ok false) (enough : 0 < b.remaining.val) :
    ∃ next, StepBudget.spend_step.observed poll b s.context = .ok (.Ok (), next) ∧
      next.remaining.val = b.remaining.val - 1 := by
  have spec := Usize.checked_sub_bv_spec b.remaining 1#usize
  cases debit : Usize.checked_sub b.remaining 1#usize with
  | none =>
    rw [debit] at spec
    scalar_tac
  | some left =>
    refine ⟨⟨left⟩, ?_, ?_⟩
    · simp only [StepBudget.spend_step.observed, reply, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, lift, debit]
    · rw [debit] at spec
      scalar_tac

theorem cancelled (poll : Poll) (s : Evaluation) (b : StepBudget)
    (reply : poll s.context = .ok true) :
    StepBudget.spend_step.observed poll b s.context = .ok (.Err .Cancelled, b) := by
  simp only [StepBudget.spend_step.observed, reply, Std.bind_ok, ↓reduceIte]

def stepLimit (stopped : Bool) (steps : Usize) (diagnostic : Diagnostic)
    (resume : Usize → Option Diagnostic) : Option Diagnostic :=
  if stopped then none
  else match steps.checked_sub 1#usize with
    | none => some diagnostic
    | some left => resume left

def oneLimit (root child : Expr) (f : Builtin) (steps : Usize) (x y : Bool) : Option Diagnostic :=
  stepLimit x steps (limitDiagnostic (site child) (toStr "evaluate")) fun left =>
    stepLimit y left (limitDiagnostic (builtinSite root f) (builtinName f)) (fun _ => none)

def twoLimit (root l r : Expr) (f : Builtin) (steps : Usize) (x y z : Bool) : Option Diagnostic :=
  stepLimit x steps (limitDiagnostic (site l) (toStr "evaluate")) fun left =>
    stepLimit y left (limitDiagnostic (site r) (toStr "evaluate")) fun right =>
      stepLimit z right (limitDiagnostic (builtinSite root f) (builtinName f)) (fun _ => none)

theorem charged_steps {steps left : Usize} (paid : steps.checked_sub 1#usize = some left) :
    steps.val = left.val + 1 := by
  have checked := Usize.checked_sub_bv_spec steps 1#usize
  rw [paid] at checked
  scalar_tac

theorem admitted_debit (poll : Poll) (s : Evaluation) (steps left : Usize)
    (running : poll s.context = .ok false) (paid : steps.checked_sub 1#usize = some left) :
    StepBudget.spend_step.observed poll ⟨steps⟩ s.context = .ok (.Ok (), ⟨left⟩) := by
  simp only [StepBudget.spend_step.observed, running, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, lift, paid]

theorem one_charges {root child : Expr} {f : Builtin} {steps : Usize}
    (ready : oneLimit root child f steps false false = none) :
    ∃ left last, steps.checked_sub 1#usize = some left ∧ left.checked_sub 1#usize = some last := by
  cases h : steps.checked_sub 1#usize with
  | none => simp [oneLimit, stepLimit, h] at ready
  | some left =>
    cases h' : left.checked_sub 1#usize with
    | none => simp [oneLimit, stepLimit, h, h'] at ready
    | some last => exact ⟨left, last, rfl, h'⟩

theorem two_charges {root l r : Expr} {f : Builtin} {steps : Usize}
    (ready : twoLimit root l r f steps false false false = none) :
    ∃ left right last, steps.checked_sub 1#usize = some left ∧
      left.checked_sub 1#usize = some right ∧ right.checked_sub 1#usize = some last := by
  cases h : steps.checked_sub 1#usize with
  | none => simp [twoLimit, stepLimit, h] at ready
  | some left =>
    cases h' : left.checked_sub 1#usize with
    | none => simp [twoLimit, stepLimit, h, h'] at ready
    | some right =>
      cases h'' : right.checked_sub 1#usize with
      | none => simp [twoLimit, stepLimit, h, h', h''] at ready
      | some last => exact ⟨left, right, last, rfl, h', h''⟩

theorem one_refusal (text : PowerDiagnostics.Text) (polls : Polls) (s : Evaluation)
    (steps : Usize) (root child : Expr) (f : Builtin) (a : Number) (x y : Bool)
    (first : polls 0#u32 s.context = .ok x) (second : x = false → polls 1#u32 s.context = .ok y)
    {d : Diagnostic} (limited : oneLimit root child f steps x y = some d) :
    ScalarRun.RefusesOne polls s steps root child f a (.Failure d) := by
  cases x with
  | true => simp [oneLimit, stepLimit] at limited
  | false =>
    cases paid : steps.checked_sub 1#usize with
    | none =>
      have eq : limitDiagnostic (site child) (toStr "evaluate") = d := by
        simpa only [oneLimit, stepLimit, Bool.false_eq_true, ↓reduceIte, paid, Option.some.injEq] using limited
      exact .inl (ScalarRun.refused_by_limit first paid (eq ▸ limit_diagnostic text _ _ _ rfl))
    | some left =>
      cases y with
      | true => simp [oneLimit, stepLimit, paid] at limited
      | false =>
        cases due : left.checked_sub 1#usize with
        | some _ => simp [oneLimit, stepLimit, paid, due] at limited
        | none =>
          have eq : limitDiagnostic (builtinSite root f) (builtinName f) = d := by
            simpa only [oneLimit, stepLimit, Bool.false_eq_true, ↓reduceIte, paid, due, Option.some.injEq] using limited
          exact .inr ⟨left, charged_steps paid, first,
            ScalarRun.refused_by_limit (second rfl) due (eq ▸ limit_diagnostic text _ _ _ rfl)⟩

theorem two_refusal (text : PowerDiagnostics.Text) (polls : Polls) (s : Evaluation)
    (steps : Usize) (root l r : Expr) (f : Builtin) (a b : Number) (x y z : Bool)
    (first : polls 0#u32 s.context = .ok x) (second : x = false → polls 1#u32 s.context = .ok y)
    (third : x = false → y = false → polls 2#u32 s.context = .ok z)
    {d : Diagnostic} (limited : twoLimit root l r f steps x y z = some d) :
    ScalarRun.RefusesTwo polls s steps root l r f a b (.Failure d) := by
  cases x with
  | true => simp [twoLimit, stepLimit] at limited
  | false =>
    cases paid : steps.checked_sub 1#usize with
    | none =>
      have eq : limitDiagnostic (site l) (toStr "evaluate") = d := by
        simpa only [twoLimit, stepLimit, Bool.false_eq_true, ↓reduceIte, paid, Option.some.injEq] using limited
      exact .inl (ScalarRun.refused_by_limit first paid (eq ▸ limit_diagnostic text _ _ _ rfl))
    | some left =>
      refine .inr ⟨left, charged_steps paid, first, ?_⟩
      cases y with
      | true => simp [twoLimit, stepLimit, paid] at limited
      | false =>
        cases due : left.checked_sub 1#usize with
        | none =>
          have eq : limitDiagnostic (site r) (toStr "evaluate") = d := by
            simpa only [twoLimit, stepLimit, Bool.false_eq_true, ↓reduceIte, paid, due, Option.some.injEq] using limited
          exact .inl (ScalarRun.refused_by_limit (second rfl) due (eq ▸ limit_diagnostic text _ _ _ rfl))
        | some right =>
          refine .inr ⟨right, charged_steps due, second rfl, ?_⟩
          cases z with
          | true => simp [twoLimit, stepLimit, paid, due] at limited
          | false =>
            cases last : right.checked_sub 1#usize with
            | some _ => simp [twoLimit, stepLimit, paid, due, last] at limited
            | none =>
              have eq : limitDiagnostic (builtinSite root f) (builtinName f) = d := by
                simpa only [twoLimit, stepLimit, Bool.false_eq_true, ↓reduceIte, paid, due, last, Option.some.injEq] using limited
              exact ScalarRun.refused_by_limit (third rfl rfl) last (eq ▸ limit_diagnostic text _ _ _ rfl)

theorem builtin_one_stopped (polls : Polls) (lib : Library)
    (root child : Expr) (f : Builtin) (a : Number)
    (s : Evaluation) (steps : Usize) (x y : Bool)
    (first : polls 0#u32 s.context = .ok x)
    (second : x = false → polls 1#u32 s.context = .ok y)
    (ready : oneLimit root child f steps x y = none)
    (stop : firstReply x y false = true) :
    evaluate.answer.observed polls s (builtinOne root child f (.Number a)) steps =
      .ok (.Err (.Runtime .Cancelled), s) := by
  apply ScalarRun.cancel_one lib polls s steps
  cases x with
  | true => exact .inl first
  | false =>
    have yTrue : y = true := by cases y <;> simp_all [firstReply]
    cases paid : steps.checked_sub 1#usize with
    | none => simp [oneLimit, stepLimit, paid] at ready
    | some left => exact .inr ⟨left, charged_steps paid, first, (second rfl).trans (congrArg _ yTrue)⟩

theorem prepared_call (s : Evaluation) (span : Span) (f : ScalarBuiltin)
    (op : Str) (xs : Slice Value) (reply : Outcome Value)
    (run : Prepared s.wide_slots s.automatic_scale span f op xs reply) :
    ∃ next, LinearScalarExtract.eval.eval_builtin_values s span (.Regular (.Scalar f)) op
      ⟨xs, 4#u8, none⟩ = .ok (reply, { s with wide_slots := next }) := by
  obtain ⟨projection, bound, call⟩ := run
  cases projection with
  | Err failure =>
    change reply = .Err failure at call
    subst reply
    refine ⟨s.wide_slots, ?_⟩
    simp only [LinearScalarExtract.eval.eval_builtin_values, StackExtract.eval.eval_builtin_values,
      StackExtract.eval.builtin_binding.validate_call, bound, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_tc_ok, core.convert.FromSame.from]
  | Ok fields =>
    obtain ⟨next, called⟩ := call
    refine ⟨next, ?_⟩
    simp only [LinearScalarExtract.eval.eval_builtin_values, StackExtract.eval.eval_builtin_values,
      StackExtract.eval.builtin_binding.validate_call, bound, Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, called, Std.uncurry_apply_pair]

theorem deliverOneWith (take : ProgramTake)
    (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) (lib : Library)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (f : Builtin)
    (root l : Expr) (a : Number) (polls : Polls) (x y : Bool)
    (accepts : Evaluation → Outcome Value → Evaluation → Prop)
    (invoke : ∀ s result t, accepts s result t →
      LinearScalarExtract.eval.eval_builtin_values s root.span f (builtinName f)
        ⟨ScalarArguments.single (.Number a), 4#u8, none⟩ = .ok (result, t))
    (compiled : LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program)
    (shape : root.kind = .Builtin f (unaryArgs l))
    (lhs : l.kind = .Number a)
    (first : polls 0#u32 ctx = .ok x) (second : x = false → polls 1#u32 ctx = .ok y)
    (limits : EvaluationLimits) (configured : limitsOf p.environment = .ok limits)
    (text : PowerDiagnostics.Text) :
    match oneLimit root l f limits.steps x y with
    | some d => Program.evaluate_with_context.observed polls p none ctx = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
    | none =>
      match firstReply x y false with
      | true => Program.evaluate_with_context.observed polls p none ctx = .ok (.Err .Cancelled)
      | false =>
        p.program.origin.span = root.span ∧ p.program.origin.operation.text p.program = .ok (builtinName f) ∧
        ∀ result t, accepts (start i ctx limits) result t →
        evaluate.answer.observed polls (start i ctx limits) p.program limits.steps = .ok (result, t) := by
  have lowered := lower_builtin_one borrowed cloned lib root l f a shape lhs
  have model := Result.ok_injective (compiled.symm.trans lowered)
  let s := start i ctx limits
  cases admission : oneLimit root l f limits.steps x y with
  | some d =>
    apply (returned take polls p i ctx limits configured).2.2.1
    apply StackDelivery.diagnostic (next := s)
    rw [model]
    exact ScalarRun.refuse_one lib polls s limits.steps root l f a _
      (one_refusal text polls s limits.steps root l f a x y first second admission)
  | none =>
    cases reply : firstReply x y false with
    | true =>
      apply (returned take polls p i ctx limits configured).2.2.2
      apply StackDelivery.stopped (next := s)
      rw [model]
      exact builtin_one_stopped polls lib root l f a s limits.steps x y first second admission reply
    | false =>
      have yes : x = false ∧ y = false := by
        cases x <;> cases y <;> simp_all [firstReply]
      rw [yes.1, yes.2] at admission
      obtain ⟨left, last, paid, paidCall⟩ := one_charges admission
      refine ⟨by rw [model]; rfl, by rw [model]; rfl, ?_⟩
      intro result t run
      rw [← compiled_run compiled (fun program => evaluate.answer.observed polls s program limits.steps)]
      exact ScheduledCallExecution.run_builtin_one borrowed cloned rangeClone asRef lib root l f a shape lhs
        s t limits.steps ⟨left⟩ ⟨last⟩ result
        (admitted_debit _ s _ _ (first.trans (congrArg _ yes.1)) paid)
        (admitted_debit _ s _ _ ((second yes.1).trans (congrArg _ yes.2)) paidCall)
        (invoke s result t run)

theorem deliverOne (take : ProgramTake)
    (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) (lib : Library)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (f : ScalarBuiltin)
    (root l : Expr) (a : Number) (polls : Polls) (x y : Bool)
    (compiled : LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok p.program)
    (shape : root.kind = .Builtin (.Regular (.Scalar f)) (unaryArgs l))
    (lhs : l.kind = .Number a)
    (first : polls 0#u32 ctx = .ok x) (second : x = false → polls 1#u32 ctx = .ok y)
    (limits : EvaluationLimits) (configured : limitsOf p.environment = .ok limits)
    (text : PowerDiagnostics.Text) :
    let fn : Builtin := .Regular (.Scalar f)
    match oneLimit root l fn limits.steps x y with
    | some d => Program.evaluate_with_context.observed polls p none ctx = .ok (.Err (.Diagnostic (mark i.source.source_id d)))
    | none =>
      match firstReply x y false with
      | true => Program.evaluate_with_context.observed polls p none ctx = .ok (.Err .Cancelled)
      | false =>
        p.program.origin.span = root.span ∧ p.program.origin.operation.text p.program = .ok (builtinName fn) ∧
        ∀ result, Prepared (start i ctx limits).wide_slots (scaleOf p.environment) root.span f
          (builtinName fn) (ScalarArguments.single (.Number a)) result →
        ∃ next, evaluate.answer.observed polls (start i ctx limits) p.program limits.steps =
          .ok (result, { start i ctx limits with wide_slots := next }) := by
  let fn : Builtin := .Regular (.Scalar f)
  let args := ScalarArguments.single (.Number a)
  have delivered := deliverOneWith take borrowed cloned rangeClone asRef lib p i ctx fn root l a polls x y
    (fun s r t => LinearScalarExtract.eval.eval_builtin_values s root.span fn (builtinName fn)
      ⟨args, 4#u8, none⟩ = .ok (r, t))
    (fun _ _ _ h => h) compiled shape lhs first second limits configured text
  cases admission : oneLimit root l (.Regular (.Scalar f)) limits.steps x y with
  | some d => simpa only [fn, admission] using delivered
  | none =>
    cases reply : firstReply x y false <;> simp only [fn, admission, reply] at delivered ⊢
    · obtain ⟨span, operation, run⟩ := delivered
      refine ⟨span, operation, fun result ready => ?_⟩
      obtain ⟨next, called⟩ := prepared_call (start i ctx limits) root.span f (builtinName fn) args result ready
      exact ⟨next, run _ _ called⟩
    · exact delivered

end
end Feelite.ScalarEvaluation
