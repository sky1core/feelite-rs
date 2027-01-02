import ProgramSource

namespace Feelite.OrderingEvaluation

open Aeneas Aeneas.Std
open PowerBudgetExtract (Polls)
open PowerBudgetExtract.eval.state (Evaluation)
open ProgramExtract.evaluation_context (EvaluationContext)
open OutcomeCall.eval (evaluate_host_aware_from_state)
open ProgramProof (Inputs start Viewed Relates emptyWideSlots limitsOf)
open ProgramExtract.program (Program)
open ProgramExtract.environment (PreparedInput PreparedInputData Environment EvaluationLimits)

noncomputable section

variable {polls : Polls}

abbrev matchesEnv (env : Environment) (data : PreparedInputData) :=
  ProgramExtract.alloc.rcs.arc.Arc.ptr_eq alloc.alloc.Global env.identity data.environment.identity

variable {p : Program} {env : Environment} {arg : PreparedInput} {data : PreparedInputData}

private theorem initial_slots :
    ProgramExtract.number.WideSlots.Insts.CoreDefaultDefault.default = .ok emptyWideSlots := by
  simp only [ProgramExtract.number.WideSlots.Insts.CoreDefaultDefault.default,
    emptyWideSlots, List.replicate_succ, List.replicate_zero]

theorem host_with (i : Inputs p) (ctx : EvaluationContext) (limits : EvaluationLimits)
    (takeSlots : ProgramProof.SlotsTake) (configured : limitsOf p.environment = .ok limits)
    (loaded : ProgramProof.read arg.backing = .ok data) :
    (do
      let slots ← ProgramExtract.number.WideSlots.Insts.CoreDefaultDefault.default
      let (reply, registers, _) ← ProgramExtract.eval.evaluate_host_aware.observed polls p.program
        (some arg.backing) p.environment ctx (.new _) slots
      .ok (reply, registers)) =
    (do
      let r ← evaluate_host_aware_from_state.observed polls
        { start i ctx limits with input := some data.slots } p.program limits.steps
      .ok (r, .new _)) := by
  have given : ProgramProof.slotsOf (some arg.backing) = .ok (some data.slots) := by
    simp only [core.option.Option.map, loaded, Std.bind_ok,
      ProgramExtract.eval.state.Evaluation.start.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared0ArcPreparedInputDataShared1HashMapUsizeValueBuildHasherDefaultSlotHasherGlobal.call_once]
    exact Std.bind_ok _ _
  rw [initial_slots, bind_tc_ok]
  exact ProgramProof.host (takeSlots emptyWideSlots) polls p.program _ _ ctx limits _ _ configured given i.environment

theorem prepared (i : Inputs p) (ctx : EvaluationContext) (limits : EvaluationLimits)
    (takeSlots : ProgramProof.SlotsTake) (configured : limitsOf p.environment = .ok limits) (bound : p.environment = some env)
    (loaded : ProgramProof.read arg.backing = .ok data) (same : matchesEnv env data = .ok true) :
    Relates i.source.source_id
      (evaluate_host_aware_from_state.observed polls { start i ctx limits with input := some data.slots } p.program limits.steps)
      (Program.evaluate_with_context.observed polls p (some arg) ctx) := by
  have link := host_with (polls := polls) i ctx limits takeSlots configured loaded
  rw [initial_slots, bind_tc_ok] at link
  have opt := i.borrowed
  have stamp := ProgramProof.stamped p i
  unfold ProgramProof.applySource at stamp
  unfold ProgramProof.read at loaded
  unfold Viewed at opt
  rw [bound] at opt link
  unfold matchesEnv at same
  unfold Relates
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (first | intro x h | intro h)
  all_goals
    have projected := link
    rw [h] at projected
    simp only [Std.bind_ok] at projected
    obtain ⟨⟨reply, registers, slots⟩, run, pair⟩ := NumberStorageProof.bind_returned projected
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective pair)
    simp only [Program.evaluate_with_context.observed, Program.run.observed, opt, core.option.Option.is_some_and,
      Program.run.closure.Insts.CoreOpsFunctionFnOnceTupleShared4EnvironmentBool.call_once,
      Program.run.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared4PreparedInputShared5ArcPreparedInputData.call_once,
      core.option.Option.map, loaded, same, ↓reduceIte, ProgramProof.initial_evaluator,
      run, Std.bind_ok, Std.uncurry_apply_pair, stamp, bound, bind_tc_ok]

theorem mismatch (ctx : EvaluationContext) (view : Viewed p.environment)
    (bound : p.environment = some env) (loaded : ProgramProof.read arg.backing = .ok data)
    (different : matchesEnv env data = .ok false) :
    Program.evaluate_with_context p (some arg) ctx = .ok (.Err .EnvironmentMismatch) := by
  unfold ProgramProof.read at loaded
  unfold matchesEnv at different
  unfold Viewed at view
  rw [bound] at view
  simp only [Program.evaluate_with_context, ProgramProof.initial_evaluator, Program.run, bound, view,
    core.option.Option.is_some_and,
    Program.run.closure.Insts.CoreOpsFunctionFnOnceTupleShared4EnvironmentBool.call_once,
    loaded, different, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]

theorem unbound (ctx : EvaluationContext) (view : Viewed p.environment)
    (absent : p.environment = none) :
    Program.evaluate_with_context p (some arg) ctx = .ok (.Err .EnvironmentMismatch) := by
  unfold Viewed at view
  rw [absent] at view
  simp only [Program.evaluate_with_context, ProgramProof.initial_evaluator, Program.run, absent, view,
    core.option.Option.is_some_and,
    Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]


end
end Feelite.OrderingEvaluation
