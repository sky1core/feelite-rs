import OrderingInstructions

namespace Feelite.OrderingEvaluation

open Aeneas Aeneas.Std
open BoundarySpec (Outcome Failure)
open OperandCall.syntax.ast (Op)
open BinaryExtract.eval (operate_binary)
open OperandCall.value (Value)
open LinearOrderingExtract.eval.linear (LinearProgram Site Operand)
open LinearOrderingExtract.eval.source_eval (Machine Progress step run_next evaluate)
open LinearOrderingExtract.eval.state (StepBudget)
open PowerBudgetExtract (Poll)
open PowerBudgetExtract.eval.state (Evaluation)
open RestatementView (Run)

noncomputable section

set_option linter.unusedSimpArgs false

variable {p : LinearProgram} {s t : Evaluation} {m n : Machine}
variable {b c : StepBudget} {poll : U32 → Poll}

theorem next_instruction
    (run : step.observed (poll m.pc) s p m b = .ok (.Ok .Continue, t, n, c)) :
    run_next.answer.observed poll s p m b =
      run_next.answer.observed poll t p n c := by
  rw [run_next.answer.observed_next]
  simp only [run, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]

theorem instruction_failure {f : Failure}
    (run : step.observed (poll m.pc) s p m b = .ok (.Err f, t, n, c)) :
    run_next.answer.observed poll s p m b = .ok (.Err f, t) := by
  rw [run_next.answer.observed_next]
  simp only [run, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_tc_eq, Std.bind_ok, Std.uncurry_apply_pair, Prod.casesOn]
  rfl

theorem finished {reg : U32} {v : Value} {last : Machine}
    (run : step.observed (poll m.pc) s p m b = .ok (.Ok (.Finish reg), t, n, c))
    (take : Machine.take_temp n reg = .ok (v, last)) :
    run_next.answer.observed poll s p m b = .ok (.Ok v, t) := by
  rw [run_next.answer.observed_next]
  simp only [run, take, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]

theorem start_run {steps : Usize}
    (machine : Machine.new p (.new _) = .ok m) (budget : StepBudget.new steps = .ok b)
    {answer : Outcome Value} (run : run_next.answer.observed poll s p m b = .ok (answer, t)) :
    evaluate.answer.observed poll s p steps = .ok (answer, t) := by
  simp only [evaluate.answer.observed_start, machine, budget, Std.bind_ok, run]

theorem start_run_result {steps : Usize}
    (machine : Machine.new p (.new _) = .ok m) (budget : StepBudget.new steps = .ok b) :
    evaluate.answer.observed poll s p steps = run_next.answer.observed poll s p m b := by
  simp only [evaluate.answer.observed_start, machine, budget, Std.bind_ok]

theorem input_refused {site : Site} {dest slot key : U32} {f : Failure}
    (instruction : Loaded p m (.Input dest slot key) site)
    (guard : checked (poll m.pc) b s.context site p = .ok (.Err f, b)) :
    run_next.answer.observed poll s p m b = .ok (.Err f, s) := by
  apply instruction_failure (m := m) (n := m) (c := b)
  simp only [step_input instruction, guard, bind_tc_eq, Std.bind_ok, Std.uncurry_apply_pair, Prod.casesOn]

theorem binary_refused {site : Site} {op : Op} {dest : U32} {a z : Operand} {f : Failure}
    (instruction : Loaded p m (.Binary op dest a z) site)
    (guard : checked (poll m.pc) b s.context site p = .ok (.Err f, b)) :
    run_next.answer.observed poll s p m b = .ok (.Err f, s) := by
  apply instruction_failure (m := m) (n := m) (c := b)
  simp only [step_binary instruction, guard, bind_tc_eq, Std.bind_ok, Std.uncurry_apply_pair, Prod.casesOn]

theorem input_cancelled {site : Site} {dest slot key : U32}
    (instruction : Loaded p m (.Input dest slot key) site)
    (stop : poll m.pc s.context = .ok true) :
    run_next.answer.observed poll s p m b = .ok (.Err (.Runtime .Cancelled), s) :=
  input_refused instruction (guard_cancelled site p stop)

theorem binary_cancelled {site : Site} {op : Op} {dest : U32} {a z : Operand}
    (instruction : Loaded p m (.Binary op dest a z) site)
    (stop : poll m.pc s.context = .ok true) :
    run_next.answer.observed poll s p m b = .ok (.Err (.Runtime .Cancelled), s) :=
  binary_refused instruction (guard_cancelled site p stop)

theorem input_failed {site : Site} {dest slot key pc : U32} {arc : Key} {spelling : Str}
    (instruction : Loaded p m (.Input dest slot key) site)
    (guard : checked (poll m.pc) b s.context site p = .ok (.Ok (), c))
    (advance : (m.pc + 1#u32 : Result U32) = .ok pc)
    (keyAt : readIndex p.names key = .ok arc) (named : readName arc = .ok spelling)
    (absent : Reads s.input (UScalar.cast .Usize slot) none) (text : PowerDiagnostics.Text) :
    run_next.answer.observed poll s p m b = .ok (.Err (.SemanticStop (missing site.span spelling)), s) := by
  apply instruction_failure (m := m) (n := { m with pc }) (c := c)
  simp only [step_input instruction, guard, advance, keyAt, named, bind_tc_eq, Std.bind_ok, Std.uncurry_apply_pair, Prod.casesOn,
    host_absent text s site.span _ spelling absent, lookupResult]

theorem input_loaded {site : Site} {dest slot key pc : U32} {arc : Key} {spelling : Str} {v : Value}
    (share : SharedCopy)
    (instruction : Loaded p m (.Input dest slot key) site)
    (guard : checked (poll m.pc) b s.context site p = .ok (.Ok (), c))
    (advance : (m.pc + 1#u32 : Result U32) = .ok pc)
    (keyAt : readIndex p.names key = .ok arc) (named : readName arc = .ok spelling)
    (bound : Reads s.input (UScalar.cast .Usize slot) (some v))
    (returns : ValueCopyReturns v) (content : ValueCopyContent v)
    (text : PowerDiagnostics.Text) (write : Machine.write { m with pc } dest v = .ok n) :
    run_next.answer.observed poll s p m b = run_next.answer.observed poll s p n c := by
  apply next_instruction (m := m) (n := n) (c := c)
  simp only [step_input instruction, guard, advance, keyAt, named,
    host share text s site.span _ spelling bound returns content, bind_tc_eq, Std.bind_ok, lookupResult, write]
  rfl

theorem input_continues {site : Site} {dest slot key pc : U32} {arc : Key} {spelling : Str} {v : Value}
    {returns : Prop} {post : Outcome Value × Evaluation → Prop}
    (instruction : Loaded p m (.Input dest slot key) site)
    (guard : checked (poll m.pc) b s.context site p = .ok (.Ok (), c))
    (advance : (m.pc + 1#u32 : Result U32) = .ok pc)
    (keyAt : readIndex p.names key = .ok arc) (named : readName arc = .ok spelling)
    (bound : Reads s.input (UScalar.cast .Usize slot) (some v))
    (copy : Run (ValueCopyReturns v) (cloneValue v) (· = v))
    (write : Machine.write { m with pc } dest v = .ok n)
    (next : Run returns (run_next.answer.observed poll s p n c) post) :
    Run (ValueCopyReturns v ∧ returns) (run_next.answer.observed poll s p m b) post := by
  rw [run_next.answer.observed_next, step_input instruction]
  simp only [guard, advance, keyAt, named, host_copy s _ _ _ bound, bind_tc_eq,
    Std.bind_ok, Std.bind_assoc, Std.uncurry_apply_pair, Prod.casesOn]
  apply run_bind copy
  simpa only [write, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]
    using next

theorem binary_failed {site : Site} {op : Op} {dest pc : U32} {lhs rhs : Operand}
    {first second : Machine} {a z : Value} {f : Failure}
    (instruction : Loaded p m (.Binary op dest lhs rhs) site)
    (guard : checked (poll m.pc) b s.context site p = .ok (.Ok (), c))
    (advance : (m.pc + 1#u32 : Result U32) = .ok pc)
    (left : Machine.read { m with pc } p lhs = .ok (a, first))
    (right : Machine.read first p rhs = .ok (z, second))
    (answer : operate_binary s site.span op a z = .ok (.Err f, t)) :
    run_next.answer.observed poll s p m b = .ok (.Err f, t) := by
  apply instruction_failure (m := m) (n := second) (c := c)
  simp only [step_binary instruction, guard, advance, left, right, answer, bind_tc_eq, Std.bind_ok, Std.uncurry_apply_pair, Prod.casesOn]

theorem binary_applied {site : Site} {op : Op} {dest pc : U32} {lhs rhs : Operand}
    {first second : Machine} {a z value : Value}
    (instruction : Loaded p m (.Binary op dest lhs rhs) site)
    (guard : checked (poll m.pc) b s.context site p = .ok (.Ok (), c))
    (advance : (m.pc + 1#u32 : Result U32) = .ok pc)
    (left : Machine.read { m with pc } p lhs = .ok (a, first))
    (right : Machine.read first p rhs = .ok (z, second))
    (answer : operate_binary s site.span op a z = .ok (.Ok value, t))
    (write : Machine.write second dest value = .ok n) :
    run_next.answer.observed poll s p m b = run_next.answer.observed poll t p n c := by
  apply next_instruction (m := m) (n := n) (c := c)
  simp only [step_binary instruction, guard, advance, left, right, answer, write, bind_tc_eq, Std.bind_ok, Std.uncurry_apply_pair, Prod.casesOn]

theorem finish_instruction {site : Site} {reg pc : U32} {value : Value} {last : Machine}
    (instruction : Loaded p m (.Finish reg) site)
    (advance : (m.pc + 1#u32 : Result U32) = .ok pc)
    (take : Machine.take_temp { m with pc } reg = .ok (value, last)) :
    run_next.answer.observed poll s p m b = .ok (.Ok value, s) :=
  finished (step_finish instruction advance) take

end
end Feelite.OrderingEvaluation
