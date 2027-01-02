import LinearScalar
import LinearLibrary

open Aeneas Aeneas.Std

namespace Feelite.CallInstructions

open OperandCall.value (Value)
open PowerBudgetExtract.eval.state (Evaluation)
open LinearScalarExtract.eval.linear (CallSite Instr LinearProgram Operand Site)
open LinearScalarExtract.eval.source_eval (Machine Progress step step_refusal)
open LinearScalarExtract.eval.state (StepBudget StepRefusal)

noncomputable section

abbrev Index (v : alloc.vec.Vec α) (i : U32) :=
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v (UScalar.cast .Usize i)

structure At (program : LinearProgram) (pc : U32) (instruction : Instr) (site : Site) : Prop where
  code : Index program.code pc = .ok instruction
  source : Index program.sites pc = .ok site

abbrev StepResult := Result (core.result.Result Progress feelite.eval.failure.EvaluationFailure ×
    Evaluation × Machine × StepBudget)

def guarded (state : Evaluation) (program : LinearProgram) (machine : Machine)
    (site : Site) (budget : StepBudget) (next : Machine → StepBudget → StepResult) : StepResult := do
  let (result, budget') ← StepBudget.spend_step budget state.context
  match result with
  | .Ok () =>
    let pc ← machine.pc + 1#u32
    next { machine with pc } budget'
  | .Err refusal =>
    let failure ← step_refusal refusal site program
    .ok (.Err failure, state, machine, budget')

theorem guarded_admitted {state : Evaluation} {program : LinearProgram} {machine : Machine}
    {site : Site} {budget nextBudget : StepBudget} {pc : U32}
    {next : Machine → StepBudget → StepResult}
    (admitted : StepBudget.spend_step budget state.context = .ok (.Ok (), nextBudget))
    (advance : (machine.pc + 1#u32 : Result U32) = .ok pc) :
    guarded state program machine site budget next = next { machine with pc } nextBudget := by
  simp only [guarded, admitted, Std.bind_ok, Std.uncurry_apply_pair, advance]

theorem guarded_refused {state : Evaluation} {program : LinearProgram} {machine : Machine}
    {site : Site} {budget nextBudget : StepBudget} {next : Machine → StepBudget → StepResult}
    {reason : StepRefusal} {failure : feelite.eval.failure.EvaluationFailure}
    (stopped : StepBudget.spend_step budget state.context = .ok (.Err reason, nextBudget))
    (refused : step_refusal reason site program = .ok failure) :
    guarded state program machine site budget next =
      .ok (.Err failure, state, machine, nextBudget) := by
  simp only [guarded, stopped, Std.bind_ok, Std.uncurry_apply_pair, refused]

theorem guarded_cancelled {state : Evaluation} {program : LinearProgram} {machine : Machine}
    {site : Site} {budget nextBudget : StepBudget} {next : Machine → StepBudget → StepResult}
    (stopped : StepBudget.spend_step budget state.context = .ok (.Err .Cancelled, nextBudget)) :
    guarded state program machine site budget next =
      .ok (.Err (.Runtime .Cancelled), state, machine, nextBudget) := by
  exact guarded_refused stopped rfl

theorem read_constant {program : LinearProgram} {machine : Machine}
    (index : U32) (value : Value)
    (found : Index program.constants index = .ok value)
    (clone : LinearScalarExtract.value.Value.Insts.CoreCloneClone.clone value = .ok value) :
    machine.read program (.Constant index) = .ok (value, machine) := by
  simp only [Machine.read, lift, Std.bind_ok, found, clone]

def writeOutcome (state : Evaluation) (machine : Machine) (dest : U32)
    (budget : StepBudget) (outcome : core.result.Result Value feelite.eval.failure.EvaluationFailure) :
    StepResult := do
  match outcome with
  | .Ok value =>
    let machine' ← machine.write dest value
    .ok (.Ok .Continue, state, machine', budget)
  | .Err failure => .ok (.Err failure, state, machine, budget)

theorem step_copy {program : LinearProgram} {machine : Machine} {site : Site}
    (state : Evaluation) (budget : StepBudget) (dest : U32) (operand : Operand)
    (atPc : At program machine.pc (.Copy dest operand) site) :
    step state program machine budget =
      guarded state program machine site budget (fun m b => do
        let (value, m') ← m.read program operand
        writeOutcome state m' dest b (.Ok value)) := by
  simp only [step, lift, Std.bind_ok, atPc.code, atPc.source, guarded]
  rfl

theorem step_finish {program : LinearProgram} {machine : Machine} {site : Site}
    (state : Evaluation) (budget : StepBudget) (dest pc : U32)
    (atPc : At program machine.pc (.Finish dest) site)
    (advance : (machine.pc + 1#u32 : Result U32) = .ok pc) :
    step state program machine budget =
      .ok (.Ok (.Finish dest), state, { machine with pc }, budget) := by
  simp only [step, lift, Std.bind_ok, atPc.code, atPc.source, advance]

theorem call_refused {program : LinearProgram} {machine : Machine} {site : Site}
    {dest first id : U32} (state : Evaluation) (budget after : StepBudget)
    (atPc : At program machine.pc (.Call dest first id) site)
    {reason : StepRefusal} {failure : feelite.eval.failure.EvaluationFailure}
    (stopped : StepBudget.spend_step budget state.context = .ok (.Err reason, after))
    (refused : step_refusal reason site program = .ok failure) :
    step state program machine budget = .ok (.Err failure, state, machine, after) := by
  simp only [step, lift, Std.bind_ok, atPc.code, atPc.source, stopped, Std.uncurry_apply_pair, refused]

theorem call_cancelled {program : LinearProgram} {machine : Machine} {site : Site}
    {dest first id : U32} (state : Evaluation) (budget after : StepBudget)
    (atPc : At program machine.pc (.Call dest first id) site)
    (stopped : StepBudget.spend_step budget state.context = .ok (.Err .Cancelled, after)) :
    step state program machine budget =
      .ok (.Err (.Runtime .Cancelled), state, machine, after) := by
  exact call_refused state budget after atPc stopped rfl

def clearArguments (machine : Machine) (window : core.ops.range.Range Usize) : Result Machine := do
  let (args, put) ← alloc.vec.Vec.index_mut
    (core.slice.index.SliceIndexRangeUsizeSlice Value) machine.registers window
  let cleared ← core.slice.Slice.fill
    LinearScalarExtract.value.Value.Insts.CoreCloneClone args .Null
  .ok { machine with registers := put cleared }

abbrev RangeClone := LinearScalarExtract.core.ops.range.Range.Insts.CoreCloneClone.clone
  core.clone.CloneUsize

abbrev RangeCloned := LinearLibrary.RangeCloned RangeClone

abbrev ArgumentsAt (machine : Machine) (window : core.ops.range.Range Usize) :=
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Value) machine.registers window

structure ArgumentWindow (machine : Machine) (first count : U32)
    (window : core.ops.range.Range Usize) (values : Slice Value) : Prop where
  start : (machine.base + UScalar.cast .Usize first : Result Usize) = .ok window.start
  stop : (window.start + UScalar.cast .Usize count : Result Usize) = .ok window.«end»
  read : ArgumentsAt machine window = .ok values

def callOutcome (machine : Machine) (window : core.ops.range.Range Usize) (dest : U32)
    (budget : StepBudget)
    (run : Result (core.result.Result Value feelite.eval.failure.EvaluationFailure × Evaluation)) :
    StepResult := do
  let (result, next) ← run
  match result with
  | .Ok value =>
    let cleared ← clearArguments machine window
    writeOutcome next cleared dest budget (.Ok value)
  | .Err failure => .ok (.Err failure, next, machine, budget)

end
end Feelite.CallInstructions
