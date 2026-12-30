import ProgramEvaluation
import RestatementView

namespace Feelite.ProgramProof

open Aeneas Aeneas.Std
open ProgramExtract
open program (Program SourceRecord)
open evaluation_context (EvaluationContext ContextValue)
open environment (Environment)
open LinearExactExtract.eval.linear (LinearProgram)
open LinearExactExtract.eval.source_eval (evaluate run_next)
open OperandCall.value (Value)
open feelite.diagnostic (Diagnostic)
open PowerBudgetExtract.eval.state (Evaluation MAX_OPERATION_UNITS)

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

theorem units : ∃ n, MAX_OPERATION_UNITS = .ok n := by
  have bits : (20 : ℤ) < (System.Platform.numBits : ℤ) := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have valid : 0 ≤ (20#i32).val := by decide
  have spec := UScalar.ShiftLeft_IScalar_spec 1#usize 20#i32 (UScalar.size .Usize)
    valid bits rfl
  cases run : MAX_OPERATION_UNITS with
  | ret v => exact ⟨v, rfl⟩
  | vis _ _ | div =>
    unfold MAX_OPERATION_UNITS at run
    rw [run] at spec
    simp only [WP.spec_vis, WP.spec_div] at spec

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
    (callbacks : Handlers) (n : Usize) : Evaluation :=
  { input := none, context := ctx, callbacks := callbacks, automatic_scale := scale,
    division_mode := mode, operations := n,
    warnings := alloc.vec.Vec.new Diagnostic, wide_slots := emptyWideSlots }

abbrev empty : Handlers := Std.Array.to_slice (Std.Array.empty host_callbacks.ValidHostFunction)

abbrev Slots := std.collections.hash.map.HashMap Std.Usize Value
  (core.hash.BuildHasherDefault slot_map.SlotHasher) alloc.alloc.Global

theorem create (slots : Option Slots) (ctx : EvaluationContext) (scale : Scale) (n : Usize)
    (cost : MAX_OPERATION_UNITS = .ok n) :
    Evaluation.with_context slots scale ctx emptyWideSlots = .ok { initial ctx scale .Div empty n with input := slots } := by
  unfold Evaluation.with_context
  simp only [cost, lift, PowerBudgetExtract.environment.DivisionMode.Insts.CoreDefaultDefault.default,
    ProgramExtract.environment.DivisionMode.Insts.CoreDefaultDefault.default, Std.bind_ok]
  rfl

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
  core.option.Option.map ProgramExtract.eval.evaluate_host_aware.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared6ArcPreparedInputDataShared7HashMapUsizeValueBuildHasherDefaultSlotHasherGlobal
    input ()

theorem host :
  ProgramTake → ∀ (polls : Polls) (e : LinearProgram)
    (input : Option (feelite.alloc.rcs.arc.Arc environment.PreparedInputData)) (env : Option Environment)
    (ctx : EvaluationContext) (n : Usize) (slots : Option Slots) (callbacks : Handlers),
    MAX_OPERATION_UNITS = .ok n → slotsOf input = .ok slots → callbacksOf env = .ok callbacks →
    (do
      let (r, registers, _) ← ProgramExtract.eval.evaluate_host_aware.observed polls e input env ctx (.new _) emptyWideSlots
      .ok (r, registers)) =
    (do
      let r ← OutcomeCall.eval.evaluate_host_aware_from_state.observed polls
        { initial ctx (scaleOf env) (modeOf env) callbacks n with input := slots } e
      .ok (r, .new _)) := by
  intro take polls e input env ctx n slots callbacks cost given loaded
  have taken : ProgramExtract.core.mem.take ProgramExtract.number.WideSlots.Insts.CoreDefaultDefault
      emptyWideSlots = .ok (emptyWideSlots, emptyWideSlots) := take.trans (by
    simp only [LinearExactExtract.core.mem.take,
      ProgramExtract.number.WideSlots.Insts.CoreDefaultDefault.default, Std.bind_ok, emptyWideSlots,
      List.replicate_succ, List.replicate_zero])
  cases env
  case' none => cases Result.ok_injective loaded
  case' some known =>
    have ready : ProgramExtract.alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global known.callbacks =
      .ok callbacks := loaded
  all_goals
    unfold ProgramExtract.eval.evaluate_host_aware.observed
    simp only [*, ProgramExtract.core.option.Option.map_or, feelite.core.option.Option.map_or,
      Std.bind_ok, ProgramExtract.eval.state.Evaluation.with_context,
      create _ _ _ n cost, lift, scaleOf, modeOf, empty,
      ProgramExtract.environment.DivisionMode.Insts.CoreDefaultDefault.default,
      ProgramExtract.eval.evaluate_host_aware.closure.Insts.CoreOpsFunctionFnOnceTupleShared6EnvironmentDecimalScale.call_once,
      ProgramExtract.eval.evaluate_host_aware.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared6EnvironmentDivisionMode.call_once,
      ProgramExtract.eval.evaluate_host_aware.closure_3.Insts.CoreOpsFunctionFnOnceTupleShared6EnvironmentShared7SliceValidHostFunction.call_once,
      evaluate.emptied.observed, initial, OutcomeCall.eval.evaluate_host_aware_from_state.observed,
      bind_tc_eq, Std.bind_assoc, Std.uncurry_apply_pair]
    refine congrArg (Std.bind _) (funext fun ⟨value, state⟩ => ?_)
    simp only [Std.uncurry_apply_pair, Std.bind_ok, Std.bind_assoc]
    refine congrArg (Std.bind _) (funext fun result => ?_)
    rcases result with _ | (_ | _ | _ | _) <;> simp only [Std.bind_ok, Std.bind_assoc] <;> try rfl
    case Ok => exact congrArg (Std.bind _) (funext fun plain => by
      cases plain <;> simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok])

end
end Feelite.ProgramProof
