import ProgramEvaluation
import RestatementView

namespace Feelite.ProgramProof

open Aeneas Aeneas.Std
open ProgramExtract
open program (Program SourceRecord)
open evaluation_context (EvaluationContext ContextValue)
open environment (Environment EvaluationLimits)
open LinearExactExtract.eval.linear (LinearProgram)
open LinearExactExtract.eval.source_eval (evaluate run_next)
open LinearExactExtract.eval.state (StepBudget)
open OperandCall.value (Value)
open feelite.diagnostic (Diagnostic)
open PowerBudgetExtract.eval.state (Evaluation)

open PowerBudgetExtract (Polls)

noncomputable section

theorem fixed_host : ProgramExtract.eval.evaluate_host_aware.observed Polls.fixed =
    ProgramExtract.eval.evaluate_host_aware := by
  funext e input env ctx registers wide_slots
  simp only [ProgramExtract.eval.evaluate_host_aware.observed, ProgramExtract.eval.evaluate_host_aware,
    evaluate.observed_fixed]

theorem fixed_program : Program.evaluate_with_context.observed Polls.fixed =
    Program.evaluate_with_context := by
  funext p input ctx
  simp only [Program.evaluate_with_context.observed, Program.evaluate_with_context, Program.run.observed,
    Program.run, fixed_host]

theorem step_guard (budget : StepBudget) (ctx : EvaluationContext)
    (cancelled : Bool) (run : EvaluationContext.is_cancelled ctx = .ok cancelled) :
    StepBudget.spend_step budget ctx = .ok
      (if cancelled then (.Err .Cancelled, budget)
       else match Usize.checked_sub budget.remaining 1#usize with
       | none => (.Err .Limit, budget)
       | some remaining => (.Ok (), ⟨remaining⟩)) := by
  cases cancelled <;> cases h : Usize.checked_sub budget.remaining 1#usize <;>
    simp only [StepBudget.spend_step, run, Std.bind_ok, lift, h,
      Bool.false_eq_true, ↓reduceIte]

def Viewed {T : Type} (x : Option T) : Prop :=
  ProgramExtract.core.option.Option.as_ref x = .ok x

def Unset : Prop :=
  ProgramExtract.core.option.Option.Insts.CoreDefaultDefault.default
    evaluation_context.CancellationSignal = .ok none

abbrev DefaultStorage :=
  ProgramExtract.alloc.rcs.arc.ArcSlice.Insts.CoreDefaultDefault.default ContextValue

theorem fresh (unset : Unset) (view : Viewed (none : Option evaluation_context.CancellationSignal))
    (heap : ∃ a, DefaultStorage = .ok a) :
    ∃ ctx, EvaluationContext.new = .ok ctx ∧ ctx.signal = none ∧
      EvaluationContext.is_cancelled ctx = .ok false := by
  obtain ⟨a, stored⟩ := heap
  unfold Unset at unset
  refine ⟨⟨none, a⟩, ?_, rfl, ?_⟩
  · unfold DefaultStorage at stored
    simp only [EvaluationContext.new, EvaluationContext.Insts.CoreDefaultDefault.default,
      unset, stored, Std.bind_ok]
  · unfold Viewed at view
    simp only [EvaluationContext.is_cancelled, view, Std.bind_ok,
      core.option.Option.is_some_and]

def emptyWideSlots : feelite.number.WideSlots :=
  ⟨Array.make 8#usize (List.replicate 8 none), 0#usize⟩

theorem initial_evaluator : ProgramExtract.program.Evaluator.new = .ok ⟨.new _, emptyWideSlots⟩ := by
  simp only [ProgramExtract.program.Evaluator.new,
    ProgramExtract.program.Evaluator.Insts.CoreDefaultDefault.default,
    ProgramExtract.alloc.vec.Vec.Insts.CoreDefaultDefault.default,
    LinearExactExtract.alloc.vec.Vec.Insts.CoreDefaultDefault.default,
    ProgramExtract.number.WideSlots.Insts.CoreDefaultDefault.default, Std.bind_ok,
    emptyWideSlots, List.replicate_succ, List.replicate_zero]

abbrev WideSlotsTake := core.default.Default feelite.number.WideSlots →
  feelite.number.WideSlots → Result (feelite.number.WideSlots × feelite.number.WideSlots)

def takeModel : WideSlotsTake := fun defaultInst slots => do
  let fresh ← defaultInst.default
  .ok (slots, fresh)

def SlotsTakeFor (take : WideSlotsTake) : Prop :=
  ∀ slots, take ProgramExtract.number.WideSlots.Insts.CoreDefaultDefault slots =
    (do
      let fresh ← ProgramExtract.number.WideSlots.Insts.CoreDefaultDefault.default
      .ok (slots, fresh))

def ProgramTakeFor (take : WideSlotsTake) : Prop :=
  take ProgramExtract.number.WideSlots.Insts.CoreDefaultDefault emptyWideSlots =
    LinearExactExtract.core.mem.take ProgramExtract.number.WideSlots.Insts.CoreDefaultDefault emptyWideSlots

def SlotsTake : Prop := SlotsTakeFor ProgramExtract.core.mem.take

def ProgramTake : Prop := ProgramTakeFor ProgramExtract.core.mem.take

theorem program_take_of_slots (take : SlotsTake) : ProgramTake := by
  simpa only [ProgramTake, ProgramTakeFor, LinearExactExtract.core.mem.take] using take emptyWideSlots

def ConstantReturns (p : Program) (i : Nat) : Prop :=
  ∀ handle, p.program.constants.val[i]? = some (.Number (.Wide handle)) →
    RestatementView.CloneReturns handle

abbrev Handlers := Slice host_callbacks.ValidHostFunction
abbrev Mode := feelite.environment.DivisionMode
abbrev Scale := ProgramExtract.feelite_decnum.DecimalScale

def initial (ctx : EvaluationContext) (scale : Scale) (mode : Mode)
    (callbacks : Handlers) (limits : EvaluationLimits) : Evaluation :=
  { input := none, context := ctx, callbacks := callbacks, automatic_scale := scale,
    division_mode := mode, operations := limits.data_units,
    memory_remaining := limits.memory_bytes,
    warnings := alloc.vec.Vec.new Diagnostic, wide_slots := emptyWideSlots }

abbrev empty : Handlers := Std.Array.to_slice (Std.Array.empty host_callbacks.ValidHostFunction)

abbrev Slots := std.collections.hash.map.HashMap Std.Usize Value
  (core.hash.BuildHasherDefault slot_map.SlotHasher) alloc.alloc.Global

theorem create (slots : Option Slots) (ctx : EvaluationContext) (scale : Scale)
    (limits : EvaluationLimits) :
    Evaluation.with_context slots scale ctx emptyWideSlots limits =
      .ok { initial ctx scale .Div empty limits with input := slots } := by
  unfold Evaluation.with_context
  simp only [lift, PowerBudgetExtract.environment.DivisionMode.Insts.CoreDefaultDefault.default,
    ProgramExtract.environment.DivisionMode.Insts.CoreDefaultDefault.default, Std.bind_ok]
  rfl

def limitsOf : Option Environment → Result EvaluationLimits
  | none => EvaluationLimits.Insts.CoreDefaultDefault.default
  | some env => .ok env.evaluation_limits

theorem limits_available (env : Option Environment) : ∃ limits, limitsOf env = .ok limits := by
  cases env with
  | some settings => exact ⟨settings.evaluation_limits, rfl⟩
  | none =>
    have bits : (20 : Int) < (System.Platform.numBits : Int) := by
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
    have shift (n : Usize) : ∃ result, n <<< 20#i32 = .ok result := by
      have spec := UScalar.ShiftLeft_IScalar_spec n 20#i32 (UScalar.size .Usize)
        (by decide) bits rfl
      cases computed : n <<< 20#i32 with
      | ret v => exact ⟨v, rfl⟩
      | vis _ _ | div => simp only [computed, WP.spec_vis, WP.spec_div] at spec
    obtain ⟨memory, hm⟩ := shift 256#usize
    obtain ⟨data, hd⟩ := shift 100#usize
    exact ⟨⟨memory, 100000000#usize, data⟩, by
      simp only [limitsOf, EvaluationLimits.Insts.CoreDefaultDefault.default, hm, hd, Std.bind_ok]⟩

abbrev read {T : Type} (arc : feelite.alloc.rcs.arc.Arc T) :=
  ProgramExtract.alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global arc

def scaleOf : Option Environment → Scale
  | none => ProgramExtract.feelite_decnum.DecimalScale.DEFAULT
  | some env => env.automatic_rounding_scale

def modeOf : Option Environment → Mode
  | none => .Div
  | some env => env.division_mode

def callbacksOf : Option Environment → Result Handlers
  | none => .ok empty
  | some env => read env.callbacks

abbrev slotsOf (input : Option (feelite.alloc.rcs.arc.Arc environment.PreparedInputData)) : Result (Option Slots) :=
  core.option.Option.map ProgramExtract.eval.state.Evaluation.start.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared0ArcPreparedInputDataShared1HashMapUsizeValueBuildHasherDefaultSlotHasherGlobal
    input ()

theorem started (input : Option (feelite.alloc.rcs.arc.Arc environment.PreparedInputData))
    (env : Option Environment) (ctx : EvaluationContext) (limits : EvaluationLimits)
    (slots : Option Slots) (callbacks : Handlers)
    (configured : limitsOf env = .ok limits) (given : slotsOf input = .ok slots)
    (loaded : callbacksOf env = .ok callbacks) :
    ProgramExtract.eval.state.Evaluation.start input env ctx emptyWideSlots =
      .ok ({ initial ctx (scaleOf env) (modeOf env) callbacks limits with input := slots }, limits.steps) := by
  have made := create slots ctx (scaleOf env) limits
  cases env with
  | none =>
    cases Result.ok_injective loaded
    simp only [limitsOf] at configured
    simp only [scaleOf] at made
    simp only [eval.state.Evaluation.start, ProgramExtract.core.option.Option.map_or_else,
      ProgramExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleEvaluationLimits.call_once,
      feelite.core.option.Option.map_or, configured, Std.bind_ok, given, made, modeOf, scaleOf]
  | some env =>
    cases Result.ok_injective configured
    simp only [scaleOf] at made
    change read env.callbacks = .ok callbacks at loaded
    simp only [eval.state.Evaluation.start, ProgramExtract.core.option.Option.map_or_else,
      eval.state.Evaluation.start.closure.Insts.CoreOpsFunctionFnOnceTupleShared0EnvironmentEvaluationLimits.call_once,
      feelite.core.option.Option.map_or,
      eval.state.Evaluation.start.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared0EnvironmentDecimalScale.call_once,
      Std.bind_ok, given, made, loaded, scaleOf, modeOf, initial]

theorem host :
  ProgramTake → ∀ (polls : Polls) (e : LinearProgram)
    (input : Option (feelite.alloc.rcs.arc.Arc environment.PreparedInputData)) (env : Option Environment)
    (ctx : EvaluationContext) (limits : EvaluationLimits) (slots : Option Slots) (callbacks : Handlers),
    limitsOf env = .ok limits → slotsOf input = .ok slots → callbacksOf env = .ok callbacks →
    (do
      let (r, registers, _) ← ProgramExtract.eval.evaluate_host_aware.observed polls e input env ctx (.new _) emptyWideSlots
      .ok (r, registers)) =
    (do
      let r ← OutcomeCall.eval.evaluate_host_aware_from_state.observed polls
        { initial ctx (scaleOf env) (modeOf env) callbacks limits with input := slots } e limits.steps
      .ok (r, .new _)) := by
  intro take polls e input env ctx limits slots callbacks configured given loaded
  have taken : ProgramExtract.core.mem.take ProgramExtract.number.WideSlots.Insts.CoreDefaultDefault
      emptyWideSlots = .ok (emptyWideSlots, emptyWideSlots) := take.trans (by
    simp only [LinearExactExtract.core.mem.take,
      ProgramExtract.number.WideSlots.Insts.CoreDefaultDefault.default, Std.bind_ok, emptyWideSlots,
      List.replicate_succ, List.replicate_zero])
  have start := started input env ctx limits slots callbacks configured given loaded
  unfold ProgramExtract.eval.evaluate_host_aware.observed
  simp only [taken, start, Std.bind_ok, Std.uncurry_apply_pair,
    evaluate.emptied.observed, OutcomeCall.eval.evaluate_host_aware_from_state.observed,
    bind_tc_eq, Std.bind_assoc]
  refine congrArg (Std.bind _) (funext fun ⟨value, state⟩ => ?_)
  simp only [Std.uncurry_apply_pair, Std.bind_ok, Std.bind_assoc]
  refine congrArg (Std.bind _) (funext fun result => ?_)
  rcases result with _ | (_ | _ | _ | _) <;> simp only [Std.bind_ok, Std.bind_assoc] <;> try rfl
  case Ok => exact congrArg (Std.bind _) (funext fun plain => by
    cases plain <;> simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok])

end
end Feelite.ProgramProof
