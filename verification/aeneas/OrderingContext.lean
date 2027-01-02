import OrderingDelivery
import OrderingHost
import OrderingProgram

namespace Feelite.OrderingEvaluation

open Aeneas Aeneas.Std
open PowerBudgetExtract (Poll Polls)
open PowerBudgetExtract.evaluation_context (EvaluationContext)
open ProgramExtract.program (Program)
open ProgramExtract.environment (PreparedInput PreparedInputData Environment EvaluationLimits)
open OutcomeCall.Ordering.eval (evaluate_host_aware_from_state)
open LinearOrderingExtract.eval.source_eval (evaluate)
open ProgramProof (Inputs read start Relates fixed_program Returned Projected Label Reports limitsOf)
open RestatementView (Run)
open feelite.diagnostic (Span)

noncomputable section

variable {p : Program} {arg : Option PreparedInput} {ctx : EvaluationContext}
  {slots : Option Slots} {v : Verdict}

inductive Admitted (p : Program) : Option PreparedInput → Option Slots → Prop where
  | absent : Admitted p none none
  | present {env : Environment} {a : PreparedInput} {data : PreparedInputData}
      (bound : p.environment = some env) (loaded : read a.backing = .ok data)
      (same : matchesEnv env data = .ok true) :
      Admitted p (some a) (some data.slots)

theorem returned (polls : U32 → Poll) (i : Inputs p) (ctx : EvaluationContext) (limits : EvaluationLimits)
    (takeSlots : ProgramProof.SlotsTake) (configured : limitsOf p.environment = .ok limits)
    (ready : Admitted p arg slots) :
    Relates i.source.source_id
      (evaluate_host_aware_from_state.observed polls { start i ctx limits with input := slots } p.program limits.steps)
      (Program.evaluate_with_context.observed polls p arg ctx) := by
  cases ready with
  | absent => exact ProgramProof.returned (takeSlots _) polls p i ctx limits configured
  | present bound loaded same => exact prepared i ctx limits takeSlots configured bound loaded same

theorem observed (takeSlots : ProgramProof.SlotsTake)
    (i : Inputs p) (poll : U32 → Poll) (ready : Admitted p arg slots)
    (limits : EvaluationLimits) (configured : limitsOf p.environment = .ok limits)
    (origin : ∀ x, v.inside = .Ok x → ∃ text, p.program.origin.operation.text p.program = .ok text)
    (run : let s := { start i ctx limits with input := slots }
      ∃ next, evaluate.answer.observed poll s p.program limits.steps = .ok (v.inside, { s with wide_slots := next })) :
    Program.evaluate_with_context.observed poll p arg ctx = (v.stamp i.source.source_id).output := by
  have link := returned poll i ctx limits takeSlots configured ready
  obtain ⟨next, raw⟩ := run
  rw [finish v rfl origin raw] at link
  exact source v link

theorem context (takeSlots : ProgramProof.SlotsTake) (i : Inputs p) (ready : Admitted p arg slots)
    (limits : EvaluationLimits) (configured : limitsOf p.environment = .ok limits)
    (origin : ∀ x, v.inside = .Ok x → ∃ text, p.program.origin.operation.text p.program = .ok text)
    (run : let s := { start i ctx limits with input := slots }
      ∃ next, evaluate.answer.observed (fun _ => Polls.fixed) s p.program limits.steps =
        .ok (v.inside, { s with wide_slots := next })) :
    Program.evaluate_with_context p arg ctx = (v.stamp i.source.source_id).output := by
  rw [← fixed_program]
  exact observed takeSlots i _ ready limits configured origin run

theorem observation_returns (takeSlots : ProgramProof.SlotsTake)
    (i : Inputs p) (poll : U32 → Poll) (ready : Admitted p arg slots)
    (limits : EvaluationLimits) (configured : limitsOf p.environment = .ok limits) {out}
    (done : Program.evaluate_with_context.observed poll p arg ctx = .ok out) :
    let s := { start i ctx limits with input := slots }
    ∃ raw, evaluate.answer.observed poll s p.program limits.steps = .ok raw := by
  have view := i.borrowed
  unfold ProgramProof.Viewed at view
  have ⟨out, returned⟩ :
      ∃ out, evaluate_host_aware_from_state.observed poll { start i ctx limits with input := slots } p.program limits.steps =
        .ok out := by
    cases ready with
    | absent =>
      simp only [Program.evaluate_with_context.observed, Program.run.observed,
        ProgramProof.initial_evaluator, core.option.Option.map, view, Std.bind_ok, Std.bind_assoc] at done
      obtain ⟨reply, executed, _⟩ := NumberStorageProof.bind_returned done
      have link := ProgramProof.host (takeSlots _) poll p.program none p.environment ctx limits
        none i.callbacks configured rfl i.environment
      rw [executed, bind_tc_ok] at link
      obtain ⟨r, result, _⟩ := NumberStorageProof.bind_returned link.symm
      exact ⟨r, result⟩
    | present bound loaded same =>
      have link := host_with (polls := poll) i ctx limits takeSlots configured loaded
      unfold ProgramProof.read at loaded
      unfold matchesEnv at same
      rw [bound] at view link
      simp only [Program.evaluate_with_context.observed, Program.run.observed,
        ProgramProof.initial_evaluator, core.option.Option.is_some_and,
        Program.run.closure.Insts.CoreOpsFunctionFnOnceTupleShared4EnvironmentBool.call_once,
        Program.run.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared4PreparedInputShared5ArcPreparedInputData.call_once,
        core.option.Option.map, loaded, same, bound, view, ↓reduceIte, bind_tc_eq,
        Std.bind_ok, Std.bind_assoc] at done
      obtain ⟨reply, executed, _⟩ := NumberStorageProof.bind_returned done
      simp only [show ProgramExtract.number.WideSlots.Insts.CoreDefaultDefault.default =
        .ok ProgramProof.emptyWideSlots from rfl, bind_tc_eq, Std.bind_ok, executed] at link
      obtain ⟨r, result, _⟩ := NumberStorageProof.bind_returned link.symm
      exact ⟨r, result⟩
  unfold evaluate_host_aware_from_state.observed at returned
  obtain ⟨r, executed, _⟩ := NumberStorageProof.bind_returned returned
  exact ⟨r, executed⟩

private theorem bind_failure_source {A B : Type} {execution : Result A} {f : A → Result B} {err : Error}
    (failure : Std.bind execution f = .fail err) (returns : ∀ a, ∃ b, f a = .ok b) :
    execution = .fail err := by
  cases execution with
  | ret a =>
    obtain ⟨b, ok⟩ := returns a
    rw [Std.bind_ok, ok] at failure
    have impossible := congrArg Result.match failure
    simp only [Result.match.ok, Result.match.fail] at impossible
    cases impossible
  | div =>
    rw [Std.bind_div] at failure
    have impossible := congrArg Result.match failure
    simp only [Result.match.div, Result.match.fail] at impossible
    cases impossible
  | vis effect next =>
    cases effect with
    | fail cause =>
      have same : Result.vis (.fail cause) next = Result.fail cause := by
        rw [Result.fail_eq_vis]
        congr
        funext x
        exact x.elim
      rw [same, Std.bind_fail] at failure
      rw [same]
      let errorOf (r : MatchResult B) : Option Error :=
        match r with
        | .vis (.fail e) _ => some e
        | _ => none
      have same := congrArg (fun r => errorOf r.match) failure
      simp only [errorOf, Result.match.fail] at same
      exact congrArg Result.fail (Option.some.inj same)

theorem observation_failure (takeSlots : ProgramProof.SlotsTake)
    (i : Inputs p) (poll : U32 → Poll) (ready : Admitted p arg slots)
    (limits : EvaluationLimits) (configured : limitsOf p.environment = .ok limits) {err : Error}
    (failed : evaluate.answer.observed poll { start i ctx limits with input := slots }
      p.program limits.steps = .fail err) :
    Program.evaluate_with_context.observed poll p arg ctx = .fail err := by
  have observedFailure : evaluate_host_aware_from_state.observed poll
      { start i ctx limits with input := slots } p.program limits.steps = .fail err := by
    simp only [evaluate_host_aware_from_state.observed, failed, Std.bind_fail]
  have view := i.borrowed
  unfold ProgramProof.Viewed at view
  cases ready with
  | absent =>
    have link := ProgramProof.host (takeSlots _) poll p.program none p.environment ctx limits
      none i.callbacks configured rfl i.environment
    unfold start at observedFailure
    rw [observedFailure, Std.bind_fail] at link
    simp only [Program.evaluate_with_context.observed, Program.run.observed,
      ProgramProof.initial_evaluator, core.option.Option.map, view, Std.bind_ok, Std.bind_assoc]
    have execution : ProgramExtract.eval.evaluate_host_aware.observed poll p.program none p.environment ctx
      (.new _) ProgramProof.emptyWideSlots = .fail err :=
      bind_failure_source link (fun a => ⟨(a.1, a.2.1), by cases a; rfl⟩)
    simp only [execution, Std.bind_fail]
  | @present env arg data bound loaded same =>
    have link := host_with (polls := poll) i ctx limits takeSlots configured loaded
    unfold ProgramProof.read at loaded
    unfold matchesEnv at same
    rw [bound] at view link
    rw [observedFailure, Std.bind_fail] at link
    simp only [Program.evaluate_with_context.observed, Program.run.observed,
      ProgramProof.initial_evaluator, core.option.Option.is_some_and,
      Program.run.closure.Insts.CoreOpsFunctionFnOnceTupleShared4EnvironmentBool.call_once,
      Program.run.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared4PreparedInputShared5ArcPreparedInputData.call_once,
      core.option.Option.map, loaded, same, bound, view, ↓reduceIte, bind_tc_eq,
      Std.bind_ok, Std.bind_assoc]
    simp only [show ProgramExtract.number.WideSlots.Insts.CoreDefaultDefault.default =
      .ok ProgramProof.emptyWideSlots from rfl, bind_tc_eq, Std.bind_ok] at link
    have execution : ProgramExtract.eval.evaluate_host_aware.observed poll p.program (some arg.backing) (some env) ctx
      (.new _) ProgramProof.emptyWideSlots = .fail err :=
      bind_failure_source link (fun a => ⟨(a.1, a.2.1), by cases a; rfl⟩)
    simp only [execution, Std.bind_fail]

theorem observed_run (takeSlots : ProgramProof.SlotsTake)
    (i : Inputs p) (poll : U32 → Poll) (ready : Admitted p arg slots)
    (limits : EvaluationLimits) (configured : limitsOf p.environment = .ok limits)
    (origin : ∀ x, v.inside = .Ok x → ∃ text, p.program.origin.operation.text p.program = .ok text)
    {returns : Prop}
    (execution : let s := { start i ctx limits with input := slots }
      Run returns (evaluate.answer.observed poll s p.program limits.steps)
        (fun raw => ∃ next, raw = (v.inside, { s with wide_slots := next }))) :
    Run returns (Program.evaluate_with_context.observed poll p arg ctx)
      (fun out => .ok out = (v.stamp i.source.source_id).output) := by
  have link := returned poll i ctx limits takeSlots configured ready
  constructor
  · intro out executed
    obtain ⟨r, ran⟩ := observation_returns takeSlots i poll ready limits configured executed
    obtain ⟨next, same⟩ := execution.1 r ran
    rw [same] at ran
    rw [finish v rfl origin ran] at link
    exact executed.symm.trans (source v link)
  · intro returns
    obtain ⟨r, ran⟩ := execution.2 returns
    obtain ⟨next, same⟩ := execution.1 r ran
    rw [same] at ran
    rw [finish v rfl origin ran] at link
    have out := source v link
    cases v <;> exact ⟨_, out⟩

def Answers (p : Program) (input : Option PreparedInput) (claim : Returned → Projected → Prop) : Prop :=
  match input with
  | none => claim (Program.evaluate p) (Program.evaluate_value p)
  | some a => claim (Program.evaluate_prepared p a) (Program.evaluate_prepared_value p a)

def exactly (v : Verdict) : Returned → Projected → Prop :=
  fun out short => out = v.output ∧ short = v.project

def faults (code op : Str) (id : Label) (span : Span) : Returned → Projected → Prop :=
  fun out short =>
    ∃ d, Reports d op id span code ∧
      out = .ok (.Ok (.NullWithError d)) ∧ short = .ok (.Err (.Diagnostic d))

def exactlyReturning (returns : Prop) (v : Verdict) : Returned → Projected → Prop :=
  fun out short =>
    Run returns out (fun r => .ok r = v.output) ∧
    Run returns short (fun r => .ok r = v.project)

def faultsReturning (returns : Prop) (code op : Str) (id : Label) (span : Span) :
    Returned → Projected → Prop :=
  fun out short =>
    ∃ d, Reports d op id span code ∧
      Run returns out (· = .Ok (.NullWithError d)) ∧
      Run returns short (· = .Err (.Diagnostic d))

theorem Answers.imp {p : Program} {input : Option PreparedInput} {a b : Returned → Projected → Prop}
    (result : Answers p input a) (map : ∀ out short, a out short → b out short) : Answers p input b := by
  cases input <;> exact map _ _ result

theorem answers (i : Inputs p)
    (ready : Admitted p arg slots)
    (takeSlots : ProgramProof.SlotsTake)
    (made : ProgramExtract.evaluation_context.EvaluationContext.new = .ok ctx)
    (limits : EvaluationLimits) (configured : limitsOf p.environment = .ok limits)
    (origin : ∀ x, v.inside = .Ok x → ∃ text, p.program.origin.operation.text p.program = .ok text)
    (run : let s := { start i ctx limits with input := slots }
      ∃ next, evaluate.answer.observed (fun _ => Polls.fixed) s p.program limits.steps =
        .ok (v.inside, { s with wide_slots := next })) :
    Answers p arg (exactly (v.stamp i.source.source_id)) := by
  have out := context takeSlots i ready limits configured origin run
  cases arg with
  | none =>
    have full : Program.evaluate p = (v.stamp i.source.source_id).output := by
      simp only [Program.evaluate, made, Std.bind_ok, out]
    have short := ProgramProof.value_only p
    rw [full] at short
    exact ⟨full, value _ short⟩
  | some a =>
    have full : Program.evaluate_prepared p a = (v.stamp i.source.source_id).output := by
      simp only [Program.evaluate_prepared, made, Std.bind_ok, out]
    have short := (ProgramProof.projections p).2 a
    rw [full] at short
    exact ⟨full, value _ short⟩

private theorem project_run {returns : Prop} {out : Returned} {short : Projected} (v : Verdict)
    (full : Run returns out (fun r => .ok r = v.output))
    (link : ProgramProof.Projects out short)
    (success : ∀ r, short = .ok r → ∃ result, out = .ok result) :
    Run returns short (fun r => .ok r = v.project) := by
  constructor
  · intro r done
    obtain ⟨result, ran⟩ := success r done
    rw [full.1 result ran] at ran
    rw [ran] at link
    exact done.symm.trans (value v link)
  · intro h
    obtain ⟨result, ran⟩ := full.2 h
    rw [full.1 result ran] at ran
    rw [ran] at link
    have projected := value v link
    cases v <;> exact ⟨_, projected⟩

theorem answers_run (takeSlots : ProgramProof.SlotsTake) (i : Inputs p)
    (ready : Admitted p arg slots)
    (made : ProgramExtract.evaluation_context.EvaluationContext.new = .ok ctx)
    (limits : EvaluationLimits) (configured : limitsOf p.environment = .ok limits)
    (origin : ∀ x, v.inside = .Ok x → ∃ text, p.program.origin.operation.text p.program = .ok text)
    {returns : Prop}
    (execution : let s := { start i ctx limits with input := slots }
      Run returns (evaluate.answer.observed (fun _ => Polls.fixed) s p.program limits.steps)
        (fun raw => ∃ next, raw = (v.inside, { s with wide_slots := next }))) :
    Answers p arg (exactlyReturning returns (v.stamp i.source.source_id)) := by
  have full := observed_run takeSlots i _ ready limits configured origin execution
  rw [fixed_program] at full
  cases arg with
  | none =>
    have direct : Program.evaluate p = Program.evaluate_with_context p none ctx := by
      simp only [Program.evaluate, made, Std.bind_ok]
    refine ⟨direct ▸ full, project_run _ (direct ▸ full) (ProgramProof.value_only p) ?_⟩
    intro r done
    unfold Program.evaluate_value at done
    obtain ⟨result, ran, _⟩ := NumberStorageProof.bind_returned done
    exact ⟨result, ran⟩
  | some a =>
    have direct : Program.evaluate_prepared p a = Program.evaluate_with_context p (some a) ctx := by
      simp only [Program.evaluate_prepared, made, Std.bind_ok]
    refine ⟨direct ▸ full, project_run _ (direct ▸ full) ((ProgramProof.projections p).2 a) ?_⟩
    intro r done
    unfold Program.evaluate_prepared_value at done
    obtain ⟨result, ran, _⟩ := NumberStorageProof.bind_returned done
    exact ⟨result, ran⟩

end
end Feelite.OrderingEvaluation
