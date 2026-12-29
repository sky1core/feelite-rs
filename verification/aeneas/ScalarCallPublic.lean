import ScheduledBuiltinCallRun
import ScalarCallBindings
import ProgramSource
import StackDelivery
import ScalarRound

namespace Feelite.ScalarEvaluation

open Aeneas Aeneas.Std BoundarySpec
open ProgramExtract.program (Program)
open ProgramExtract.evaluation_context (EvaluationContext)
open ProgramProof
open PowerBudgetExtract (Poll Polls)
open PowerBudgetExtract.eval.state (Evaluation MAX_OPERATION_UNITS)
open OperandCall.value (Value)
open OutcomeCall.«syntax».ast (Expr)
open OutcomeCall.«syntax».names (Builtin ScalarBuiltin)
open LinearScalarExtract.eval.linear (LinearProgram)
open LinearScalarExtract.eval.source_eval (evaluate)
open LinearScalarExtract.eval.state (StepBudget)
open ScheduledCallInstructions ScheduledCallExecution
open CallLowering (Library builtinOne builtinSite builtinName lower_builtin_one unaryArgs copy site)
open ScalarFrames (Prepared)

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

theorem builtin_one_stopped (polls : Polls) (lib : Library)
    (root child : Expr) (f : Builtin) (a : Number)
    (s : Evaluation) (x y : Bool)
    (first : polls 0#u32 s.context = .ok x)
    (second : x = false → polls 1#u32 s.context = .ok y)
    (stop : firstReply x y false = true) :
    evaluate.answer.observed polls s (builtinOne root child f (.Number a)) =
      .ok (.Err (.Runtime .Cancelled), s) := by
  let p := builtinOne root child f (.Number a)
  have load : At p 0#u32 (.Copy 1#u32 (.Constant 0#u32)) (site child) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have target : At p 1#u32 (.Call 0#u32 1#u32 0#u32) (builtinSite root f) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  apply run (initial_two rfl) initial_budget
  cases x with
  | true =>
    apply Run.refused
    rw [step_copy s _ _ _ load, guarded_cancelled (cancelled _ _ _ first)]
  | false =>
    have yTrue : y = true := by cases y <;> simp_all [firstReply]
    obtain ⟨budget, guard, _⟩ := admitted _ s ⟨1000000#usize⟩ first (by decide)
    have constant : Index p.constants 0#u32 = .ok (.Number a) := index_vector _ _ rfl rfl
    have cloned : LinearScalarExtract.value.Value.Insts.CoreCloneClone.clone (.Number a) = .ok (.Number a) := by
      simp only [LinearScalarExtract.value.Value.Insts.CoreCloneClone.clone, copy lib, Std.bind_ok]
    have copied := copy_admitted (next := 1#u32) load constant cloned
      (items := [.Null, .Null]) (bound := by simp; scalar_tac) (offset := 1) rfl (by scalar_tac) guard (by rfl)
    apply Run.next (by simpa only [List.set] using copied)
    apply Run.refused
    have stopped := cancelled _ s budget ((second rfl).trans (congrArg _ yTrue))
    exact call_cancelled (polls := polls) s budget budget target stopped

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
    (root l : Expr)
    (a : Number) (polls : Polls) (x y : Bool)
    (accepts : Evaluation → Outcome Value → Evaluation → Prop)
    (invoke : ∀ s result t, accepts s result t →
      LinearScalarExtract.eval.eval_builtin_values s root.span f (builtinName f)
        ⟨ScalarArguments.single (.Number a), 4#u8, none⟩ = .ok (result, t))
    (compiled : LinearProgram.lower root = .ok p.program)
    (shape : root.kind = .Builtin f (unaryArgs l))
    (lhs : l.kind = .Number a)
    (first : polls 0#u32 ctx = .ok x) (second : x = false → polls 1#u32 ctx = .ok y) :
    match firstReply x y false with
    | true => Program.evaluate_with_context.observed polls p none ctx = .ok (.Err .Cancelled)
    | false => ∃ n : Usize, MAX_OPERATION_UNITS = .ok n ∧
        p.program.origin.span = root.span ∧ p.program.origin.operation.text p.program = .ok (builtinName f) ∧
        ∀ result t, accepts (start i ctx n) result t →
        evaluate.answer.observed polls (start i ctx n) p.program = .ok (result, t) := by
  have lowered := lower_builtin_one borrowed cloned lib root l f a shape lhs
  have model := Result.ok_injective (compiled.symm.trans lowered)
  obtain ⟨n, cost⟩ := units
  let s := start i ctx n
  cases reply : firstReply x y false with
  | true =>
    apply (returned take polls p i ctx n cost).2.2.2
    apply StackDelivery.stopped (next := s)
    rw [model]
    exact builtin_one_stopped polls lib root l f a s x y first second reply
  | false =>
    have yes : x = false ∧ y = false := by
      cases x <;> cases y <;> simp_all [firstReply]
    obtain ⟨b₁, guard₁, count₁⟩ := admitted (polls 0#u32) s ⟨1000000#usize⟩
      (first.trans (congrArg _ yes.1)) (by decide)
    obtain ⟨b₂, guard₂, _⟩ := admitted (polls 1#u32) s b₁
      ((second yes.1).trans (congrArg _ yes.2)) (by scalar_tac)
    refine ⟨n, cost, by rw [model]; rfl,
      by rw [model]; rfl, ?_⟩
    intro result t run
    rw [← compiled_run compiled (evaluate.answer.observed polls s)]
    exact ScheduledCallExecution.run_builtin_one borrowed cloned rangeClone asRef lib root l f a shape lhs
        s t b₁ b₂ result guard₁ guard₂
        (invoke s result t run)

theorem deliverOne (take : ProgramTake)
    (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : ScheduledCallInstructions.RangeCloned) (asRef : ScheduledCallInstructions.AsRefNone) (lib : Library)
    (p : Program) (i : Inputs p) (ctx : EvaluationContext) (f : ScalarBuiltin)
    (root l : Expr)
    (a : Number) (polls : Polls) (x y : Bool)
    (compiled : LinearProgram.lower root = .ok p.program)
    (shape : root.kind = .Builtin (.Regular (.Scalar f)) (unaryArgs l))
    (lhs : l.kind = .Number a)
    (first : polls 0#u32 ctx = .ok x) (second : x = false → polls 1#u32 ctx = .ok y) :
    match firstReply x y false with
    | true => Program.evaluate_with_context.observed polls p none ctx = .ok (.Err .Cancelled)
    | false => ∃ n : Usize, MAX_OPERATION_UNITS = .ok n ∧
        p.program.origin.span = root.span ∧ p.program.origin.operation.text p.program = .ok (builtinName (.Regular (.Scalar f))) ∧
        ∀ result, Prepared (start i ctx n).wide_slots (scaleOf p.environment) root.span f
          (builtinName (.Regular (.Scalar f))) (ScalarArguments.single (.Number a)) result →
        ∃ next, evaluate.answer.observed polls (start i ctx n) p.program =
          .ok (result, { start i ctx n with wide_slots := next }) := by
  let fn : Builtin := .Regular (.Scalar f)
  let args := ScalarArguments.single (.Number a)
  have delivered := deliverOneWith take borrowed cloned rangeClone asRef lib p i ctx fn root l a polls x y
    (fun s r t => LinearScalarExtract.eval.eval_builtin_values s root.span fn (builtinName fn)
      ⟨args, 4#u8, none⟩ = .ok (r, t))
    (fun _ _ _ h => h) compiled shape lhs first second
  cases reply : firstReply x y false <;> simp only [reply] at delivered ⊢
  · obtain ⟨n, cost, span, operation, run⟩ := delivered
    refine ⟨n, cost, span, operation, fun result ready => ?_⟩
    obtain ⟨next, called⟩ := prepared_call (start i ctx n) root.span f (builtinName fn) args result ready
    exact ⟨next, run _ _ called⟩
  · exact delivered

end
end Feelite.ScalarEvaluation
