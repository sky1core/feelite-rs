import OrderingHost
import OrderingObservations

namespace Feelite.OrderingEvaluation

open Aeneas Aeneas.Std
open BoundarySpec (Span Number Failure Outcome)
open OperandCall.value (Value)
open OutcomeCall.«syntax».ast (Expr)
open PowerBudgetExtract (Poll Polls)
open PowerBudgetExtract.eval.state (Evaluation)
open ExactStack

noncomputable section

set_option linter.unusedSimpArgs false

open BinaryExtract.eval (operate_binary)

open LinearOrderingExtract.eval.linear (Instr LinearProgram Operand Site)
open LinearOrderingExtract.eval.source_eval (Machine Progress step step_refusal)
open LinearOrderingExtract.eval.state (StepBudget)
open PowerBudgetExtract.evaluation_context (EvaluationContext)

abbrev readIndex {T : Type} (items : alloc.vec.Vec T) (i : U32) :=
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) items (UScalar.cast .Usize i)

def Loaded (p : LinearProgram) (m : Machine) (instruction : Instr) (site : Site) : Prop :=
  readIndex p.code m.pc = .ok instruction ∧ readIndex p.sites m.pc = .ok site

def checked (poll : Poll) (b : StepBudget) (ctx : EvaluationContext) (site : Site) (p : LinearProgram) :
    Result (Outcome Unit × StepBudget) :=
  Std.bind (StepBudget.spend_step.observed poll b ctx) (Std.uncurry fun reply next =>
    match reply with
    | .Ok () => .ok (.Ok (), next)
    | .Err refusal => Std.bind (step_refusal refusal site p) fun failure =>
      .ok (.Err failure, next))

theorem guard_cancelled {poll : Poll} {ctx : EvaluationContext} {b : StepBudget}
    (site : Site) (p : LinearProgram) (stop : poll ctx = .ok true) :
    checked poll b ctx site p = .ok (.Err (.Runtime .Cancelled), b) := by
  simp only [checked, StepBudget.spend_step.observed, stop, Std.bind_ok, Std.uncurry_apply_pair,
    ite_true, show step_refusal .Cancelled site p = .ok (.Runtime .Cancelled) from rfl, Std.bind_ok]

theorem guard_active {poll : Poll} {ctx : EvaluationContext} {b : StepBudget} {left : Usize}
    (site : Site) (p : LinearProgram) (active : poll ctx = .ok false)
    (available : Usize.checked_sub b.remaining 1#usize = some left) :
    checked poll b ctx site p = .ok (.Ok (), ⟨left⟩) := by
  simp only [checked, StepBudget.spend_step.observed, active, Std.bind_ok, Std.uncurry_apply_pair,
    Bool.false_eq_true, ↓reduceIte, available, lift]

variable {p : LinearProgram} {m : Machine} {site : Site} {s : Evaluation}
variable {pc : U32} {poll : Poll} {b : StepBudget}

theorem step_input {dest slot key : U32} (loaded : Loaded p m (.Input dest slot key) site) :
    step.observed poll s p m b =
      (do
        let (check, nextBudget) ← checked poll b s.context site p
        match check with
        | .Err f => .ok (.Err f, s, m, nextBudget)
        | .Ok () => do
          let nextPc ← m.pc + 1#u32
          let keyValue ← readIndex p.names key
          let spelling ← readName keyValue
          let outcome ← StackExtract.eval.eval_host s site.span (UScalar.cast .Usize slot) spelling
          match outcome with
          | .Err f => .ok (.Err f, s, { m with pc := nextPc }, nextBudget)
          | .Ok value =>
            let written ← Machine.write { m with pc := nextPc } dest value
            .ok (.Ok .Continue, s, written, nextBudget)) := by
  rcases loaded with ⟨instr, position⟩
  simp only [step.observed, lift, readIndex] at instr position ⊢
  simp only [instr, position, Std.bind_ok, bind_tc_eq]
  unfold checked
  rw [Std.bind_assoc]
  congr 1
  funext pair
  rcases pair with ⟨reply, next⟩
  cases reply with
  | Err f => simp only [Std.uncurry_apply_pair, Std.bind_assoc, Std.bind_ok, bind_tc_ok,
      bind_tc_eq]
  | Ok u =>
    cases u
    simp only [Std.uncurry_apply_pair, Std.bind_ok, bind_tc_ok, bind_tc_eq]
    congr 1
    funext nextPc
    congr 1
    funext keyValue
    congr 1
    funext spellingText
    congr 1
    funext result
    cases result <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem step_binary {op : OperandCall.syntax.ast.Op} {dest : U32} {left right : Operand}
    (loaded : Loaded p m (.Binary op dest left right) site) :
    step.observed poll s p m b =
      (do
        let (check, nextBudget) ← checked poll b s.context site p
        match check with
        | .Err f => .ok (.Err f, s, m, nextBudget)
        | .Ok () => do
          let nextPc ← m.pc + 1#u32
          let (a, m₁) ← Machine.read { m with pc := nextPc } p left
          let (c, m₂) ← Machine.read m₁ p right
          let (result, state) ← operate_binary s site.span op a c
          match result with
          | .Err f => .ok (.Err f, state, m₂, nextBudget)
          | .Ok value =>
            let written ← Machine.write m₂ dest value
            .ok (.Ok .Continue, state, written, nextBudget)) := by
  rcases loaded with ⟨instr, position⟩
  simp only [step.observed, lift, readIndex] at instr position ⊢
  simp only [instr, position, Std.bind_ok, bind_tc_eq]
  unfold checked
  rw [Std.bind_assoc]
  congr 1
  funext pair
  rcases pair with ⟨reply, next⟩
  cases reply with
  | Err f => simp only [Std.uncurry_apply_pair, Std.bind_assoc, Std.bind_ok, bind_tc_ok, bind_tc_eq]
  | Ok u =>
    cases u
    simp only [Std.uncurry_apply_pair, Std.bind_ok, bind_tc_ok, bind_tc_eq]
    congr 1
    funext nextPc
    congr 1
    funext pair
    rcases pair with ⟨a, first⟩
    simp only [Std.uncurry_apply_pair]
    congr 1
    funext pair
    rcases pair with ⟨c, second⟩
    simp only [Std.uncurry_apply_pair]
    congr 1
    funext pair
    rcases pair with ⟨result, state⟩
    cases result <;> simp [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem step_finish {reg : U32} (loaded : Loaded p m (.Finish reg) site)
    (advance : (m.pc + 1#u32 : Result U32) = .ok pc) :
    step.observed poll s p m b = .ok (.Ok (.Finish reg), s, { m with pc }, b) := by
  rcases loaded with ⟨instr, position⟩
  simp only [step.observed, lift, readIndex] at instr position ⊢
  simp only [instr, position, advance, Std.bind_ok]

end
end Feelite.OrderingEvaluation
