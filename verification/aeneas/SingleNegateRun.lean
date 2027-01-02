import BuiltinCallInstruction
import CallExecution

namespace Feelite.ProgramSingle

open Aeneas Aeneas.Std
open OperandCall.value (Value)
open PowerBudgetExtract.eval.state (Evaluation)
open OutcomeCall.«syntax».ast (Expr)
open LinearScalarExtract.eval.linear (Instr LinearProgram Lower Site)
open LinearScalarExtract.eval.source_eval (Machine step evaluate)
open LinearScalarExtract.eval.state (StepBudget)
open CallLowering CallInstructions CallExecution

set_option linter.unusedSimpArgs false

noncomputable section

def negateSite (root : Expr) : Site := ⟨root.span, .Static (toStr "-")⟩

def negateProgram (root : Expr) (x : Value) : LinearProgram :=
  { code := vector [.Negate 0#u32 (.Constant 0#u32), .Finish 0#u32]
    sites := vector [negateSite root, negateSite root]
    constants := vector [x]
    names := alloc.vec.Vec.new _
    keys := alloc.vec.Vec.new _
    contexts := alloc.vec.Vec.new _
    calls := alloc.vec.Vec.new _
    functions := alloc.vec.Vec.new _
    indexes := alloc.vec.Vec.new _
    row_names := alloc.vec.Vec.new _
    filters := alloc.vec.Vec.new _
    iterations := alloc.vec.Vec.new _
    registers := 2#u32
    origin := negateSite root }

theorem lower_negate (lib : Library) (root child : Expr) (x : Value)
    (shape : root.kind = .Negate child)
    (literal : (child.kind = .Null ∧ x = .Null) ∨ ∃ n, child.kind = .Number n ∧ x = .Number n) :
    LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩ = .ok (negateProgram root x) := by
  have original : Expr.mk root.span root.kind root.height = root := by cases root; rfl
  simp only [LinearProgram.lower, original]
  simp only [Lower.operation, shape, Std.bind_ok,
    Std.uncurry_apply_pair, lift,
    Lower.allocate, show (0#u32 + 1#u32 : Result U32) = .ok 1#u32 by rfl]
  rw [Lower.lower_into, Lower.lower_expr]
  simp only [shape, core.option.Option.unwrap_or, lift, Std.bind_ok, Std.uncurry_apply_pair,
    show (0#u32 + 1#u32 : Result U32) = .ok 1#u32 by rfl,
    show core.cmp.impls.OrdU32.max 0#u32 1#u32 = 1#u32 by rfl,
    show core.cmp.impls.OrdU32.max 1#u32 1#u32 = 1#u32 by rfl]
  rw [Lower.operand, Lower.lower_expr]
  rcases literal with ⟨arg, rfl⟩ | ⟨n, arg, rfl⟩ <;>
    simp only [arg, copy lib, core.option.Option.unwrap_or, Lower.place_constant, Lower.constant, append_empty, Lower.place_leaf,
      lift, Std.bind_ok, Std.uncurry_apply_pair,
      show (1#u32 + 1#u32 : Result U32) = .ok 2#u32 by rfl,
      show core.cmp.impls.OrdU32.max 1#u32 2#u32 = 2#u32 by rfl,
      show core.cmp.impls.OrdU32.max 2#u32 2#u32 = 2#u32 by rfl,
      Lower.emit, Lower.emit_at, Lower.operation, shape, push_empty, append_single,
      Lower.finish_expr, push_single,
      show (0#u32 + 1#u32 : Result U32) = .ok 1#u32 by rfl,
      LinearScalarExtract.core.mem.take,
      LinearScalarExtract.alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  all_goals exact lower_empty_bodies (negateProgram root _) 2#u32

theorem negate_run (root : Expr) (x : Value) (state : Evaluation) (steps : Usize)
    (budget : StepBudget) (reply : core.result.Result Value feelite.eval.failure.EvaluationFailure)
    (admit : StepBudget.spend_step ⟨steps⟩ state.context = .ok (.Ok (), budget))
    (clone : LinearScalarExtract.value.Value.Insts.CoreCloneClone.clone x = .ok x)
    {slots : feelite.number.WideSlots}
    (negated : LinearScalarExtract.eval.finish_negate state.wide_slots root.span x = .ok (reply, slots)) :
    evaluate.answer state (negateProgram root x) steps = .ok (reply, { state with wide_slots := slots }) := by
  let program := negateProgram root x
  have load : At program 0#u32 (.Negate 0#u32 (.Constant 0#u32)) (negateSite root) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have halt : At program 1#u32 (.Finish 0#u32) (negateSite root) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have constant : Index program.constants 0#u32 = .ok x := index_vector _ _ rfl rfl
  apply run (initial_two (program := program) rfl) (initial_budget steps)
  have instruction := step_negate state ⟨steps⟩ 0#u32 (.Constant 0#u32)
    (machine := registers 0#u32 (vector [.Null, .Null])) load
  rw [guarded_admitted (pc := 1#u32) admit (by rfl)] at instruction
  simp only [read_constant 0#u32 x constant clone, negateSite, Std.bind_ok, Std.uncurry_apply_pair,
    negated] at instruction
  cases reply with
  | Err err => exact Run.refused (by simpa only [writeOutcome] using instruction)
  | Ok v =>
    have write := write_at 1#u32 0#u32 0 .Null v (items := [.Null, .Null])
      (bound := by simp; scalar_tac) rfl (zero_register _) (by rfl)
    have advanceWrite : ({ registers 0#u32 (vector [.Null, .Null]) with pc := 1#u32 } : Machine).write
        0#u32 v = .ok (registers 1#u32 (vector [v, .Null])) := write
    have next : step state program (registers 0#u32 (vector [.Null, .Null])) ⟨steps⟩ =
        .ok (.Ok .Continue, { state with wide_slots := slots },
          registers 1#u32 (vector [v, .Null]), budget) := by
      simpa only [writeOutcome, advanceWrite, List.set, Std.bind_ok] using instruction
    apply Run.next next
    apply Run.returned (step_finish { state with wide_slots := slots } budget 0#u32 2#u32 halt (by rfl))
    exact take_at 2#u32 0#u32 0 v (items := [v, .Null]) (bound := by simp; scalar_tac) rfl
      (zero_register _) (by rfl)

theorem negate_cancelled (root : Expr) (x : Value) (state : Evaluation) (steps : Usize)
    (budget : StepBudget)
    (stop : StepBudget.spend_step ⟨steps⟩ state.context = .ok (.Err .Cancelled, budget)) :
    evaluate.answer state (negateProgram root x) steps = .ok (.Err (.Runtime .Cancelled), state) := by
  let program := negateProgram root x
  have load : At program 0#u32 (.Negate 0#u32 (.Constant 0#u32)) (negateSite root) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  apply run (initial_two (program := program) rfl) (initial_budget steps)
  apply Run.refused
  rw [step_negate state ⟨steps⟩ 0#u32 (.Constant 0#u32) load, guarded_cancelled stop]

theorem negate_exhausted (root : Expr) (x : Value) (state : Evaluation) (steps : Usize)
    (budget : StepBudget) (failure : feelite.eval.failure.EvaluationFailure)
    (stop : StepBudget.spend_step ⟨steps⟩ state.context = .ok (.Err .Limit, budget))
    (refused : LinearScalarExtract.eval.source_eval.step_refusal .Limit (negateSite root) (negateProgram root x) =
      .ok failure) :
    evaluate.answer state (negateProgram root x) steps = .ok (.Err failure, state) := by
  let program := negateProgram root x
  have load : At program 0#u32 (.Negate 0#u32 (.Constant 0#u32)) (negateSite root) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  apply run (initial_two (program := program) rfl) (initial_budget steps)
  apply Run.refused (n := registers 0#u32 (vector [.Null, .Null])) (budget' := budget)
  rw [step_negate state ⟨steps⟩ 0#u32 (.Constant 0#u32) load]
  change LinearScalarExtract.eval.source_eval.step_refusal .Limit (negateSite root) program =
    .ok failure at refused
  simp only [guarded, stop, refused, Std.bind_ok, Std.uncurry_apply_pair]

end
end Feelite.ProgramSingle
