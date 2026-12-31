import IntervalInstructions

namespace Feelite.IntervalRun

open Aeneas Aeneas.Std
open OperandCall.value (Value)
open PowerBudgetExtract.eval.state (Evaluation)
open PowerBudgetExtract.evaluation_context (EvaluationContext)
open LinearIntervalExtract.eval.linear (LinearProgram Operand Site)
open LinearIntervalExtract.eval.source_eval (Machine run_next step)
open LinearIntervalExtract.eval.state (StepBudget)
open IntervalInstructions

noncomputable section

theorem run_stop (s : Evaluation) {state : Evaluation} (p : LinearProgram)
    (m next : Machine) (b left : StepBudget) (failure : Failure)
    (refused : step s p m b = .ok (.Err failure, state, next, left)) :
    run_next.answer s p m b = .ok (.Err failure, state) := by
  rw [run_next.answer_next]
  simp only [refused, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
    bind_tc_ok]

theorem run_continue (s : Evaluation) {state : Evaluation} (p : LinearProgram)
    (m next : Machine) (b left : StepBudget)
    (moved : step s p m b = .ok (.Ok .Continue, state, next, left)) :
    run_next.answer s p m b = run_next.answer state p next left := by
  conv => lhs; rw [run_next.answer_next]
  simp only [moved, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]

theorem run_start (s : Evaluation) (p : LinearProgram) (m : Machine) (b : StepBudget)
    (steps : Usize) (initial : Machine.new p (.new _) = .ok m) (budget : StepBudget.new steps = .ok b) :
    LinearIntervalExtract.eval.source_eval.evaluate.answer s p steps = run_next.answer s p m b := by
  simp only [LinearIntervalExtract.eval.source_eval.evaluate.answer_start, initial, budget, Std.bind_ok]

theorem run_finish (s : Evaluation) (p : LinearProgram)
    (m cleared : Machine) (b : StepBudget) (site : Site) (dest pc : U32) (v : Value)
    (atSite : instructionAt p m (.Finish dest) site)
    (advance : (m.pc + 1#u32 : Result U32) = .ok pc)
    (take : Machine.take_temp {m with pc} dest = .ok (v, cleared)) :
    run_next.answer s p m b = .ok (.Ok v, s) := by
  rw [run_next.answer_next]
  simp only [step_finish s p m b site dest pc atSite advance, take, Std.bind_ok,
    Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]

theorem input_refused (s : Evaluation) (p : LinearProgram)
    (m : Machine) (before after : StepBudget) (site : Site) (dest slot key pc : U32)
    (nameArc : OperandCall.alloc.rcs.arc.Arc Str) (spelling : Str) (failure : Failure)
    (loaded : instructionAt p m (.Input dest slot key) site)
    (admitted : before.spend_step s.context = .ok (.Ok (), after))
    (offset : (m.pc + 1#u32 : Result U32) = .ok pc)
    (stored : alloc.vec.Vec.index
      (core.slice.index.SliceIndexUsizeSlice (OperandCall.alloc.rcs.arc.Arc Str))
      p.names (UScalar.cast .Usize key) = .ok nameArc)
    (named : LinearIntervalExtract.alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref
      alloc.alloc.Global nameArc = .ok spelling)
    (lookup : LinearIntervalExtract.eval.eval_host s site.span (UScalar.cast .Usize slot) spelling =
      .ok (.Err failure)) :
    run_next.answer s p m before = .ok (.Err failure, s) := by
  apply run_stop s p m {m with pc} before after failure
  rw [step_input s p m before site dest slot key loaded]
  simp only [admitted, offset, stored, named, lookup, Std.bind_ok, Std.uncurry_apply_pair]

structure Cursor where
  state : Evaluation
  machine : Machine
  budget : StepBudget

inductive Prefix (p : LinearProgram) : Nat → Cursor → Cursor → Prop
  | empty (first : Cursor) : Prefix p 0 first first
  | next {k : Nat} {first second last : Cursor}
      (moved : step first.state p first.machine first.budget =
        .ok (.Ok .Continue, second.state, second.machine, second.budget))
      (debit : second.budget.remaining.val + 1 = first.budget.remaining.val)
      (rest : Prefix p k second last) : Prefix p (k + 1) first last

theorem Prefix.remaining {p k first last} (path : Prefix p k first last) :
    k + last.budget.remaining.val = first.budget.remaining.val := by
  induction path with
  | empty => simp
  | next _ debit _ rest => omega

section Rows

variable (s : Evaluation) (p : LinearProgram)
  (dest id : U32) (operand : Operand) (rowFailure : Failure → Prop)

def AtRow (m : Machine) (site : Site) : Prop :=
  instructionAt p m (.Outlined (.IterationNext dest operand id)) site

def Exhausted (first : Cursor) (work : Nat) (site : Site) (op : Str) : Prop :=
  ∃ count last, Prefix p count first last ∧ count < work ∧
    AtRow p dest id operand last.machine site ∧ site.operation.text p = .ok op ∧
    last.budget.remaining.val = 0 ∧
    last.budget.spend_step last.state.context = .ok (.Err .Limit, last.budget)

def RowRejected (first : Cursor) (work : Nat) (e : Failure) : Prop :=
  ∃ count last site nextState nextMachine nextBudget, Prefix p count first last ∧ count < work ∧
    AtRow p dest id operand last.machine site ∧ 0 < last.budget.remaining.val ∧
    step last.state p last.machine last.budget = .ok (.Err e, nextState, nextMachine, nextBudget)

inductive ResultOfRows (first : Cursor) (work : Nat) (value : Value) : Outcome Value → Prop
  | complete : ResultOfRows first work value (.Ok value)
  | row_limit (e : Failure) (limited : rowFailure e) (reached : RowRejected p dest id operand first work e) :
      ResultOfRows first work value (.Err e)
  | exhausted (site : Site) (op : Str) (reached : Exhausted p dest id operand first work site op) :
      ResultOfRows first work value (.Err (IntervalInstructions.exhausted site op))

theorem ResultOfRows.prepend {first second : Cursor} {work : Nat} {value : Value} {r : Outcome Value}
    (entry : step first.state p first.machine first.budget =
      .ok (.Ok .Continue, second.state, second.machine, second.budget))
    (spent : second.budget.remaining.val + 1 = first.budget.remaining.val)
    (result : ResultOfRows p dest id operand rowFailure second work value r) :
    ResultOfRows p dest id operand rowFailure first (work + 1) value r := by
  cases result with
  | complete => exact .complete
  | row_limit e reason reached =>
    obtain ⟨k, last, site, s, m, b, path, count, atSite, paid, bad⟩ := reached
    exact .row_limit e reason ⟨k + 1, last, site, s, m, b, .next entry spent path,
      Nat.succ_lt_succ count, atSite, paid, bad⟩
  | exhausted site op reached =>
    obtain ⟨k, last, path, count, atSite, label, empty, failed⟩ := reached
    exact .exhausted site op ⟨k + 1, last, .next entry spent path,
      Nat.succ_lt_succ count, atSite, label, empty, failed⟩

def MemoryOnly (before after : Evaluation) : Prop :=
  {after with memory_remaining := before.memory_remaining} = before

theorem MemoryOnly.then {before middle final : Evaluation}
    (first : MemoryOnly before middle) (second : MemoryOnly middle final) : MemoryOnly before final := by
  unfold MemoryOnly at *
  exact (congrArg (fun s : Evaluation => {s with memory_remaining := before.memory_remaining}) second).trans first

theorem rows
    (text : PowerDiagnostics.Text)
    (invariant : Nat → Evaluation → Machine → Prop) (value : Value) (validValue : Prop)
    (poll : ∀ i state m, invariant (i + 1) state m → EvaluationContext.is_cancelled state.context = .ok false)
    (closed : ∀ state m, invariant 0 state m → ∃ site pc cleared,
      instructionAt p m (.Finish dest) site ∧ (m.pc + 1#u32 : Result U32) = .ok pc ∧
      Machine.take_temp {m with pc} dest = .ok (value, cleared) ∧ validValue)
    (atRow : ∀ i state m, invariant (i + 1) state m →
      ∃ site op, AtRow p dest id operand m site ∧ site.operation.text p = .ok op)
    (advance : ∀ i state m b, invariant (i + 1) state m → 0 < b.remaining.val →
      (∃ state' m' b', step state p m b = .ok (.Ok .Continue, state', m', b') ∧
        b'.remaining.val + 1 = b.remaining.val ∧ MemoryOnly state state' ∧ invariant i state' m') ∨
      (∃ e state' m' b', rowFailure e ∧ step state p m b = .ok (.Err e, state', m', b') ∧ MemoryOnly state state'))
    (remaining : Nat) (state : Evaluation) (m : Machine) (b : StepBudget) (ready : invariant remaining state m) :
    ∃ result final, ResultOfRows p dest id operand rowFailure ⟨state, m, b⟩ remaining value result ∧
      run_next.answer state p m b = .ok (result, final) ∧
      MemoryOnly state final ∧ (result = .Ok value → remaining ≤ b.remaining.val ∧ validValue) := by
  induction remaining generalizing state m b with
  | zero =>
    obtain ⟨site, pc, cleared, atFinish, next, take, valid⟩ := closed state m ready
    exact ⟨.Ok value, state, .complete, run_finish state p m cleared b site dest pc value atFinish next take,
      by cases state; rfl, fun _ => ⟨Nat.zero_le _, valid⟩⟩
  | succ remaining ih =>
    obtain ⟨site, op, atSite, label⟩ := atRow remaining state m ready
    by_cases empty : b.remaining.val = 0
    · have guard := guard_exhausted b state.context (poll remaining state m ready) empty
      exact ⟨_, state, .exhausted site op ⟨0, _, .empty _, Nat.zero_lt_succ _, atSite, label, empty, guard⟩,
        run_stop state p m m b b _
          (next_exhausted text state p m b site dest id operand atSite (poll remaining state m ready) empty op label),
        by cases state; rfl, fun eq => by cases eq⟩
    · rcases advance remaining state m b ready (Nat.pos_of_ne_zero empty) with
        ⟨state', m', b', moved, debit, kept, next⟩ | ⟨failure, state', m', b', limited, refused, kept⟩
      · obtain ⟨result, final, status, ran, memory, count⟩ := ih state' m' b' next
        refine ⟨result, final, status.prepend p dest id operand rowFailure moved debit, (run_continue state p m m' b b' moved).trans ran, kept.then memory, ?_⟩
        intro returned
        obtain ⟨used, valid⟩ := count returned
        exact ⟨by omega, valid⟩
      · have reached : RowRejected p dest id operand ⟨state, m, b⟩ (remaining + 1) failure :=
          ⟨0, _, site, _, _, _, .empty _, Nat.zero_lt_succ _, atSite, Nat.pos_of_ne_zero empty, refused⟩
        exact ⟨_, state', .row_limit failure limited reached, run_stop state p m m' b b' failure refused, kept, fun eq => by cases eq⟩

end Rows
end
end Feelite.IntervalRun
