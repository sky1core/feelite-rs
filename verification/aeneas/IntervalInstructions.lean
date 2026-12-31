import LinearInterval
import PowerDiagnostics
import Batteries.Tactic.OpenPrivate

namespace Feelite.IntervalInstructions

open Aeneas Aeneas.Std
open feelite.diagnostic (Span)
abbrev Failure := feelite.eval.failure.EvaluationFailure
abbrev Outcome := fun T => core.result.Result T Failure
open OperandCall.value (Value)
open PowerBudgetExtract.eval.state (Evaluation)
open PowerBudgetExtract.evaluation_context (EvaluationContext)
open LinearIntervalExtract.eval.linear (Instr IterationSite LinearProgram Operand Operation Outlined Site)
open LinearIntervalExtract.eval.source_eval (Iteration Machine Progress step step_outlined step_refusal)
open LinearIntervalExtract.eval.state (StepBudget)
open private make from PowerDiagnostics

noncomputable section

def instructionAt (p : LinearProgram) (m : Machine) (instr : Instr) (site : Site) : Prop :=
  let ix := UScalar.cast .Usize m.pc
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Instr) p.code ix = .ok instr ∧
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Site) p.sites ix = .ok site

def iterationAt (p : LinearProgram) (id : U32) (point : IterationSite) : Prop :=
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice IterationSite)
    p.iterations (UScalar.cast .Usize id) = .ok point

abbrev StepResult := Result (Outcome Progress × Evaluation × Machine × StepBudget)

def afterOutlined (s : Evaluation) (m : Machine) (b : StepBudget)
    (p : LinearProgram) (site : Site) (instr : Outlined) : StepResult := do
  let (checked, budget) ← b.spend_step s.context
  match checked with
  | .Err refusal => do
    let failure ← step_refusal refusal site p
    .ok (.Err failure, s, m, budget)
  | .Ok () => do
    let pc ← m.pc + 1#u32
    let (r, state, updated) ← step_outlined s p {m with pc} site instr
    match r with
    | .Ok () => .ok (.Ok .Continue, state, updated, budget)
    | .Err failure => .ok (.Err failure, state, updated, budget)

theorem step_beginIteration (s : Evaluation) (p : LinearProgram)
    (m : Machine) (b : StepBudget) (site : Site) (dest id : U32) (operand : Operand)
    (atSite : instructionAt p m (.Outlined (.BeginIteration dest operand id)) site) :
    step s p m b = afterOutlined s m b p site (.BeginIteration dest operand id) := by
  obtain ⟨instr, location⟩ := atSite
  simp only [step, afterOutlined, lift, Std.bind_ok, instr, location]
  congr 1
  funext r
  rcases r with ⟨r, budget⟩
  cases r with
  | Err f => rfl
  | Ok u =>
    cases u
    simp only [Std.uncurry_apply_pair]
    congr 1
    funext pc
    congr 1
    funext output
    rcases output with ⟨outcome, state, updated⟩
    cases outcome with
    | Ok u =>
      cases u
      simp [core.result.Result.Insts.CoreOpsTry.branch]
    | Err failure =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

theorem step_iterationNext (s : Evaluation) (p : LinearProgram)
    (m : Machine) (b : StepBudget) (site : Site) (dest id : U32) (operand : Operand)
    (atSite : instructionAt p m (.Outlined (.IterationNext dest operand id)) site) :
    step s p m b = afterOutlined s m b p site (.IterationNext dest operand id) := by
  obtain ⟨instr, location⟩ := atSite
  simp only [step, afterOutlined, lift, Std.bind_ok, instr, location]
  congr 1
  funext r
  rcases r with ⟨r, budget⟩
  cases r with
  | Err f => rfl
  | Ok u =>
    cases u
    simp only [Std.uncurry_apply_pair]
    congr 1
    funext pc
    congr 1
    funext output
    rcases output with ⟨outcome, state, updated⟩
    cases outcome with
    | Ok u =>
      cases u
      simp [core.result.Result.Insts.CoreOpsTry.branch]
    | Err failure =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

theorem outlined_admitted {s state : Evaluation} {p : LinearProgram}
    {m advanced updated : Machine} {before after : StepBudget} {site : Site} {instr : Outlined}
    {pc : U32} {outcome : Outcome Unit}
    (instruction : step s p m before = afterOutlined s m before p site instr)
    (spent : before.spend_step s.context = .ok (.Ok (), after))
    (next : (m.pc + 1#u32 : Result U32) = .ok pc)
    (advancedAt : advanced = {m with pc})
    (ran : step_outlined s p advanced site instr = .ok (outcome, state, updated)) :
    step s p m before = .ok ((match outcome with
      | .Ok () => .Ok .Continue
      | .Err error => .Err error), state, updated, after) := by
  subst advanced
  rw [instruction]
  cases outcome with
  | Ok u => cases u; simp only [afterOutlined, spent, next, ran, Std.bind_ok, Std.uncurry_apply_pair]
  | Err error => simp only [afterOutlined, spent, next, ran, Std.bind_ok, Std.uncurry_apply_pair]

def exhausted (site : Site) (operation : Str) : Failure :=
  .Failure ⟨site.span, .Borrowed (toStr "RESOURCE_LIMIT"), operation,
    toStr "evaluated expression limit exceeded", none, toStr ""⟩

theorem refusal_limit (text : PowerDiagnostics.Text) (site : Site) (p : LinearProgram)
    (operation : Str) (label : site.operation.text p = .ok operation) :
    step_refusal .Limit site p = .ok (exhausted site operation) := by
  simp only [step_refusal, make text, label, feelite.diagnostic.Diagnostic.at_operation,
    core.convert.IntoFrom.into, text.2.1, Std.bind_ok, exhausted]
  rfl

theorem guard (b : StepBudget) (ctx : EvaluationContext) (reply : Bool)
    (poll : EvaluationContext.is_cancelled ctx = .ok reply) :
    b.spend_step ctx = .ok (if reply then (.Err .Cancelled, b) else
      match Usize.checked_sub b.remaining 1#usize with
      | none => (.Err .Limit, b)
      | some left => (.Ok (), ⟨left⟩)) := by
  cases reply
  · simp only [StepBudget.spend_step, LinearIntervalExtract.evaluation_context.EvaluationContext.is_cancelled,
      poll, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, lift]
    cases Usize.checked_sub b.remaining 1#usize <;> rfl
  · simp [StepBudget.spend_step, LinearIntervalExtract.evaluation_context.EvaluationContext.is_cancelled,
      poll, Std.bind_ok]

theorem guard_exhausted (b : StepBudget) (ctx : EvaluationContext)
    (poll : EvaluationContext.is_cancelled ctx = .ok false) (empty : b.remaining.val = 0) :
    b.spend_step ctx = .ok (.Err .Limit, b) := by
  rw [guard b ctx false poll]
  have bound := Usize.checked_sub_bv_spec b.remaining 1#usize
  cases sub : Usize.checked_sub b.remaining 1#usize with
  | none => rfl
  | some left => simp only [sub] at bound; scalar_tac

theorem begin_firstRow (s : Evaluation) (p : LinearProgram) (m readSrc readEnd bound : Machine)
    (site : Site) (point : IterationSite) (dest id : U32) (operand : Operand)
    (first item : Value) (ending : Option (Span × Value)) (opened queued : Iteration)
    (rows : alloc.vec.Vec Iteration)
    (slot : iterationAt p id point)
    (sourceRead : m.read p operand = .ok (first, readSrc))
    (endRead : match point.end with
      | none => ending = none ∧ readEnd = readSrc
      | some (loc, op) => ∃ last, readSrc.read p op = .ok (last, readEnd) ∧ ending = some (loc, last))
    (operation : Str) (label : site.operation.text p = .ok operation)
    (openedAt : LinearIntervalExtract.eval.source_eval.open_iteration point operation first ending =
      .ok (.Ok (some opened)))
    (next : opened.next = .ok (some item, queued))
    (write : readEnd.write point.binding item = .ok bound)
    (push : alloc.vec.Vec.push bound.iterations queued = .ok rows) :
    step_outlined s p m site (.BeginIteration dest operand id) =
      .ok (.Ok (), s, {bound with iterations := rows}) := by
  unfold iterationAt at slot
  cases stop : point.end with
  | none =>
    rw [stop] at endRead
    obtain ⟨rfl, rfl⟩ := endRead
    simp only [step_outlined, label, lift, slot, sourceRead, stop, openedAt, next,
      write, push, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]
  | some endOperand =>
    rcases endOperand with ⟨loc, op⟩
    rw [stop] at endRead
    obtain ⟨last, read, rfl⟩ := endRead
    simp only [step_outlined, label, lift, slot, sourceRead, stop, read, openedAt,
      next, write, push, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]

theorem begin_null (s : Evaluation) (p : LinearProgram) (m readSrc readEnd : Machine)
    (site : Site) (point : IterationSite) (dest id : U32) (operand : Operand)
    (first : Value) (ending : Option (Span × Value))
    (slot : iterationAt p id point)
    (sourceRead : m.read p operand = .ok (first, readSrc))
    (endRead : match point.end with
      | none => ending = none ∧ readEnd = readSrc
      | some (loc, op) => ∃ last, readSrc.read p op = .ok (last, readEnd) ∧ ending = some (loc, last))
    (operation : Str) (label : site.operation.text p = .ok operation)
    (openedAt : LinearIntervalExtract.eval.source_eval.open_iteration point operation first ending =
      .ok (.Ok none)) :
    step_outlined s p m site (.BeginIteration dest operand id) = (do
      let written ← readEnd.write dest .Null
      .ok (.Ok (), s, {written with pc := point.done})) := by
  unfold iterationAt at slot
  cases stop : point.end with
  | none =>
    rw [stop] at endRead
    obtain ⟨rfl, rfl⟩ := endRead
    simp only [step_outlined, label, lift, slot, sourceRead, stop, openedAt, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]
  | some endOperand =>
    rcases endOperand with ⟨loc, op⟩
    rw [stop] at endRead
    obtain ⟨last, read, rfl⟩ := endRead
    simp only [step_outlined, label, lift, slot, sourceRead, stop, read, openedAt, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]

theorem next_bind (s state : Evaluation) (p : LinearProgram) (m read bound : Machine)
    (site : Site) (point : IterationSite) (dest id : U32) (operand : Operand)
    (v item : Value) (row recorded queued : Iteration)
    (view : Slice Iteration) (restore : Slice Iteration → alloc.vec.Vec Iteration)
    (replaceLast : Option Iteration → Slice Iteration)
    (slot : iterationAt p id point)
    (body : m.read p operand = .ok (v, read))
    (stack : alloc.vec.Vec.deref_mut read.iterations = (view, restore))
    (top : LinearIntervalExtract.core.slice.Slice.last_mut view = .ok (some row, replaceLast))
    (record : row.record s site.span v = .ok (.Ok false, recorded, state))
    (next : recorded.next = .ok (some item, queued))
    (write : Machine.write {read with iterations := restore (replaceLast (some queued))}
      point.binding item = .ok bound) :
    step_outlined s p m site (.IterationNext dest operand id) =
      .ok (.Ok (), state, {bound with pc := point.body}) := by
  unfold iterationAt at slot
  simp only [step_outlined, lift, body, slot, stack, top, record, next, write,
    Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
    Bool.false_eq_true, ↓reduceIte]

theorem next_complete (s recordedState finishedState : Evaluation) (p : LinearProgram) (m read cleared finished : Machine)
    (site : Site) (point : IterationSite) (dest id : U32) (operand : Operand)
    (v result : Value) (row recorded queued : Iteration)
    (view : Slice Iteration) (restore : Slice Iteration → alloc.vec.Vec Iteration)
    (replaceLast : Option Iteration → Slice Iteration) (outer : alloc.vec.Vec Iteration)
    (slot : iterationAt p id point)
    (body : m.read p operand = .ok (v, read))
    (stack : alloc.vec.Vec.deref_mut read.iterations = (view, restore))
    (top : LinearIntervalExtract.core.slice.Slice.last_mut view = .ok (some row, replaceLast))
    (record : row.record s site.span v = .ok (.Ok false, recorded, recordedState))
    (lastRow : recorded.next = .ok (none, queued))
    (pop : LinearIntervalExtract.alloc.vec.Vec.pop alloc.alloc.Global
      (restore (replaceLast (some queued))) = .ok (some queued, outer))
    (clear : Machine.write {read with iterations := outer} point.binding .Null = .ok cleared)
    (finish : queued.finish recordedState site.span = .ok (.Ok result, finishedState))
    (write : cleared.write dest result = .ok finished) :
    step_outlined s p m site (.IterationNext dest operand id) = .ok (.Ok (), finishedState, finished) := by
  unfold iterationAt at slot
  simp only [step_outlined, lift, body, slot, stack, top, record, lastRow, clear, pop, finish, write,
    Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
    core.option.Option.expect, Result.ofOption, Bool.false_eq_true, ↓reduceIte]

theorem next_finish_refused (s recordedState finishedState : Evaluation) (p : LinearProgram) (m read cleared : Machine)
    (site : Site) (point : IterationSite) (dest id : U32) (operand : Operand)
    (v : Value) (failure : Failure) (row recorded queued : Iteration)
    (view : Slice Iteration) (restore : Slice Iteration → alloc.vec.Vec Iteration)
    (replaceLast : Option Iteration → Slice Iteration) (outer : alloc.vec.Vec Iteration)
    (slot : iterationAt p id point)
    (body : m.read p operand = .ok (v, read))
    (stack : alloc.vec.Vec.deref_mut read.iterations = (view, restore))
    (top : LinearIntervalExtract.core.slice.Slice.last_mut view = .ok (some row, replaceLast))
    (record : row.record s site.span v = .ok (.Ok false, recorded, recordedState))
    (lastRow : recorded.next = .ok (none, queued))
    (pop : LinearIntervalExtract.alloc.vec.Vec.pop alloc.alloc.Global
      (restore (replaceLast (some queued))) = .ok (some queued, outer))
    (clear : Machine.write {read with iterations := outer} point.binding .Null = .ok cleared)
    (finish : queued.finish recordedState site.span = .ok (.Err failure, finishedState)) :
    step_outlined s p m site (.IterationNext dest operand id) = .ok (.Err failure, finishedState, cleared) := by
  unfold iterationAt at slot
  simp only [step_outlined, lift, body, slot, stack, top, record, lastRow, clear, pop, finish,
    Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
    core.option.Option.expect, Result.ofOption, Bool.false_eq_true, ↓reduceIte,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok]

theorem next_record_refused (s state : Evaluation) (p : LinearProgram) (m read : Machine)
    (site : Site) (point : IterationSite) (dest id : U32) (operand : Operand)
    (v : Value) (row recorded : Iteration) (failure : Failure)
    (view : Slice Iteration) (restore : Slice Iteration → alloc.vec.Vec Iteration)
    (replaceLast : Option Iteration → Slice Iteration)
    (slot : iterationAt p id point)
    (body : m.read p operand = .ok (v, read))
    (stack : alloc.vec.Vec.deref_mut read.iterations = (view, restore))
    (top : LinearIntervalExtract.core.slice.Slice.last_mut view = .ok (some row, replaceLast))
    (record : row.record s site.span v = .ok (.Err failure, recorded, state)) :
    step_outlined s p m site (.IterationNext dest operand id) =
      .ok (.Err failure, state, {read with iterations := restore (replaceLast (some recorded))}) := by
  unfold iterationAt at slot
  simp only [step_outlined, lift, body, slot, stack, top, record, Std.bind_ok, Std.uncurry_apply_pair,
    core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok]

theorem step_input (s : Evaluation) (p : LinearProgram)
    (m : Machine) (b : StepBudget) (site : Site) (dest slot key : U32)
    (atSite : instructionAt p m (.Input dest slot key) site) :
    step s p m b = (do
      let (check, budget) ← b.spend_step s.context
      match check with
      | .Err refusal => do
        let failure ← step_refusal refusal site p
        .ok (.Err failure, s, m, budget)
      | .Ok () => do
        let pc ← m.pc + 1#u32
        let nameArc ← alloc.vec.Vec.index
          (core.slice.index.SliceIndexUsizeSlice (OperandCall.alloc.rcs.arc.Arc Str))
          p.names (UScalar.cast .Usize key)
        let spelling ← LinearIntervalExtract.alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global nameArc
        let result ← LinearIntervalExtract.eval.eval_host s site.span (UScalar.cast .Usize slot) spelling
        match result with
        | .Err failure => .ok (.Err failure, s, {m with pc}, budget)
        | .Ok v =>
          let updated ← Machine.write {m with pc} dest v
          .ok (.Ok .Continue, s, updated, budget)) := by
  rcases atSite with ⟨instr, position⟩
  simp only [step, lift, instr, position, Std.bind_ok]
  congr 1
  funext reply
  rcases reply with ⟨reply, budget⟩
  cases reply with
  | Err f => rfl
  | Ok u =>
    cases u
    simp only [Std.uncurry_apply_pair]
    congr 1
    funext pc
    congr 1
    funext nameArc
    congr 1
    funext spelling
    congr 1
    funext result
    cases result <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem step_finish (s : Evaluation) (p : LinearProgram) (m : Machine)
    (b : StepBudget) (site : Site) (dest pc : U32) (atSite : instructionAt p m (.Finish dest) site)
    (advance : (m.pc + 1#u32 : Result U32) = .ok pc) :
    step s p m b = .ok (.Ok (.Finish dest), s, {m with pc}, b) := by
  obtain ⟨instr, location⟩ := atSite
  simp only [step, lift, Std.bind_ok, instr, location, advance]


theorem next_exhausted (text : PowerDiagnostics.Text) (s : Evaluation) (p : LinearProgram)
    (m : Machine) (b : StepBudget) (site : Site) (dest id : U32) (operand : Operand)
    (atSite : instructionAt p m (.Outlined (.IterationNext dest operand id)) site)
    (poll : EvaluationContext.is_cancelled s.context = .ok false) (empty : b.remaining.val = 0)
    (operation : Str) (label : site.operation.text p = .ok operation) :
    step s p m b = .ok (.Err (exhausted site operation), s, m, b) := by
  rw [step_iterationNext s p m b site dest id operand atSite]
  simp only [afterOutlined, guard_exhausted b s.context poll empty, Std.bind_ok,
    Std.uncurry_apply_pair, refusal_limit text site p operation label]

theorem begin_open_refused (s : Evaluation) (p : LinearProgram) (m readSrc readEnd : Machine)
    (site : Site) (point : IterationSite) (dest id : U32) (operand : Operand)
    (first : Value) (ending : Option (Span × Value)) (failure : Failure)
    (slot : iterationAt p id point)
    (sourceRead : m.read p operand = .ok (first, readSrc))
    (endRead : match point.end with
      | none => ending = none ∧ readEnd = readSrc
      | some (loc, op) => ∃ last, readSrc.read p op = .ok (last, readEnd) ∧ ending = some (loc, last))
    (operation : Str) (label : site.operation.text p = .ok operation)
    (openedAt : LinearIntervalExtract.eval.source_eval.open_iteration point operation first ending =
      .ok (.Err failure)) :
    step_outlined s p m site (.BeginIteration dest operand id) = .ok (.Err failure, s, readEnd) := by
  unfold iterationAt at slot
  cases stop : point.end with
  | none =>
    rw [stop] at endRead
    obtain ⟨rfl, rfl⟩ := endRead
    simp only [step_outlined, label, lift, slot, sourceRead, stop, openedAt, Std.bind_ok,
      Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok]
  | some endOperand =>
    rcases endOperand with ⟨loc, op⟩
    rw [stop] at endRead
    obtain ⟨last, read, rfl⟩ := endRead
    simp only [step_outlined, label, lift, slot, sourceRead, stop, read, openedAt, Std.bind_ok,
      Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok]

end
end Feelite.IntervalInstructions
