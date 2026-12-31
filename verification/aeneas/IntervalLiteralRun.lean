import IntervalMachine
import IntervalRun
import IntervalCursor
import IntervalList

open Aeneas Aeneas.Std

namespace Feelite.IntervalLiteralRun

open OperandCall.value (Value Collection)
open feelite.number (Number)
open OutcomeCall.syntax.ast (Expr)
open PowerBudgetExtract.eval.state (Evaluation)
open PowerBudgetExtract.evaluation_context (EvaluationContext)
open LinearIntervalExtract.eval.linear (LinearProgram)
open LinearIntervalExtract.eval.source_eval (Machine Iteration step run_next evaluate)
open LinearIntervalExtract.eval.state (StepBudget)
open LinearIntervalExtract.eval.builtin_collection (ListBuilder)
open LinearIntervalExtract.iteration.iteration_output (Size)
open IntervalInstructions
open IntervalMachine
open IntervalRun (MemoryOnly)

noncomputable section

abbrev CloneNumber (n : Number) : Prop :=
  LinearIntervalExtract.number.Number.Insts.CoreCloneClone.clone n = .ok n

structure StackAccess : Prop where
  pop : ∀ row : Iteration, LinearIntervalExtract.alloc.vec.Vec.pop alloc.alloc.Global (vector [row]) =
    .ok (some row, alloc.vec.Vec.new _)

private theorem top (row : Iteration) :
    LinearIntervalExtract.core.slice.Slice.last_mut (vector [row]).slice =
      .ok (some row, fun replacement => (vector [replacement.getD row]).slice) := by
  rfl

inductive Rows (body : Number) (span : feelite.diagnostic.Span)
    (value : Value) (rowFailure : Failure → Prop) : Nat → ListBuilder → Evaluation → Prop
  | record_refused {i out next state state' error}
      (recorded : out.push state span (toStr "for") (.Number body) = .ok (.Err error, next, state'))
      (kept : MemoryOnly state state') (limited : rowFailure error) :
      Rows body span value rowFailure (i + 1) out state
  | more {i out next state state'}
      (recorded : out.push state span (toStr "for") (.Number body) = .ok (.Ok (), next, state'))
      (kept : MemoryOnly state state')
      (remaining : Rows body span value rowFailure (i + 1) next state') :
      Rows body span value rowFailure (i + 2) out state
  | last {out next state state' final collection}
      (recorded : out.push state span (toStr "for") (.Number body) = .ok (.Ok (), next, state'))
      (finished : next.finish state' span (toStr "for") = .ok (.Ok (.List collection), final))
      (kept : MemoryOnly state final) (returned : value = .List collection) :
      Rows body span value rowFailure 1 out state
  | finish_refused {out next state state' final error}
      (recorded : out.push state span (toStr "for") (.Number body) = .ok (.Ok (), next, state'))
      (finished : next.finish state' span (toStr "for") = .ok (.Err error, final))
      (kept : MemoryOnly state final) (limited : rowFailure error) :
      Rows body span value rowFailure 1 out state

private theorem record_ok (row : Iteration) {out next : ListBuilder} {s charged : Evaluation}
    {span : feelite.diagnostic.Span} {n : Number} (list : row.result = .List out)
    (recorded : out.push s span (toStr "for") (.Number n) = .ok (.Ok (), next, charged)) :
    row.record s span (.Number n) = .ok (.Ok false, {row with result := .List next}, charged) := by
  simp [Iteration.record, list, recorded, core.result.Result.Insts.CoreOpsTry.branch]

private theorem record_failed (row : Iteration) {out next : ListBuilder} {s refused : Evaluation}
    {span : feelite.diagnostic.Span} {n : Number} {e : Failure} (list : row.result = .List out)
    (recorded : out.push s span (toStr "for") (.Number n) = .ok (.Err e, next, refused)) :
    row.record s span (.Number n) = .ok (.Err e, {row with result := .List next}, refused) := by
  simp [Iteration.record, list, recorded, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

private def initial : Machine :=
  machine 0#u32 (vector [.Null, .Null, .Null]) (alloc.vec.Vec.new _)

private def active (pc : U32) (binding : Value) (row : Iteration) : Machine :=
  machine pc (vector [.Null, binding, .Null]) (vector [row])

private def closed (pc : U32) (value : Value) : Machine :=
  machine pc (vector [value, .Null, .Null]) (alloc.vec.Vec.new _)

inductive Invariant (body : Number) (span : feelite.diagnostic.Span)
    (value : Value) (rowFailure : Failure → Prop) (ctx : EvaluationContext) :
    Nat → Evaluation → Machine → Prop
  | done {s} (list : ∃ c, value = .List c) :
      Invariant body span value rowFailure ctx 0 s (closed 2#u32 value)
  | row {remaining} {binding : Number} {row out k s}
      (bound : IntervalCursor.Encodes binding (k - 1))
      (list : row.result = .List out)
      (cursor : ∀ output, IntervalCursor.Remaining remaining k {row with result := output})
      (builder : Rows body span value rowFailure (remaining + 1) out s)
      (context : s.context = ctx) :
      Invariant body span value rowFailure ctx (remaining + 1) s (active 1#u32 (.Number binding) row)

variable {root l r : Expr} {a b n : Number}
private abbrev program (root l r : Expr) (a b n : Number) := IntervalLowering.program root l r a b n

private theorem begin_site :
    instructionAt (program root l r a b n) initial
      (.Outlined (.BeginIteration 0#u32 (.Constant 0#u32) 0#u32)) (IntervalLowering.site root) :=
  ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩

private theorem next_site (binding : Value) (row : Iteration) :
    instructionAt (program root l r a b n) (active 1#u32 binding row)
      (.Outlined (.IterationNext 0#u32 (.Constant 2#u32) 0#u32)) (IntervalLowering.site root) :=
  ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩

private theorem finish_site (v : Value) :
    instructionAt (program root l r a b n) (closed 2#u32 v)
      (.Finish 0#u32) (IntervalLowering.site root) :=
  ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩

private theorem point_at :
    iterationAt (program root l r a b n) 0#u32 (IntervalLowering.point l r) :=
  index_vector _ _ rfl rfl

private theorem literal_read (m : Machine) (clone : CloneNumber n) :
    m.read (program root l r a b n) (.Constant 2#u32) = .ok (.Number n, m) :=
  read_constant _ _ _ _ (index_vector _ _ rfl rfl) clone

private theorem close_take (value : Value) :
    (closed 3#u32 value).take_temp 0#u32 = .ok (value, closed 3#u32 .Null) :=
  take_at _ _ _ 0 _ rfl (zero_register _) rfl

private theorem next_binding (pc : U32) (old value : Value) (row : Iteration) :
    (active pc old row).write 1#u32 value = .ok (active pc value row) :=
  write_at _ _ _ 1 _ _ rfl (zero_register _) rfl

private theorem initial_binding (pc : U32) (value : Value) :
    (machine pc (vector [.Null, .Null, .Null]) (alloc.vec.Vec.new _)).write 1#u32 value =
      .ok (machine pc (vector [.Null, value, .Null]) (alloc.vec.Vec.new _)) :=
  write_at _ _ _ 1 _ _ rfl (zero_register _) rfl

private theorem clear_binding (pc : U32) (old : Value) :
    (machine pc (vector [.Null, old, .Null]) (alloc.vec.Vec.new _)).write 1#u32 .Null =
      .ok (closed pc .Null) :=
  write_at _ _ _ 1 _ _ rfl (zero_register _) rfl

private theorem store_result (pc : U32) (v : Value) :
    (closed pc .Null).write 0#u32 v = .ok (closed pc v) :=
  write_at _ _ _ 0 _ _ rfl (zero_register _) rfl

private theorem pushed (row : Iteration) :
    alloc.vec.Vec.push (alloc.vec.Vec.new _) row = .ok (vector [row]) := by
  unfold alloc.vec.Vec.push
  rw [dite_eq_left (by simp; scalar_tac)]
  rfl

theorem row_steps (lib : StackAccess) (clone : CloneNumber n) (ctx : EvaluationContext)
    (poll : EvaluationContext.is_cancelled ctx = .ok false)
    (value : Value) (rowFailure : Failure → Prop) (i : Nat) (s : Evaluation) (m : Machine) (before : StepBudget)
    (inv : Invariant n root.span value rowFailure ctx (i + 1) s m) (available : 0 < before.remaining.val) :
    let p := program root l r a b n
    (∃ s' m' after, step s p m before = .ok (.Ok .Continue, s', m', after) ∧
      after.remaining.val + 1 = before.remaining.val ∧ MemoryOnly s s' ∧ Invariant n root.span value rowFailure ctx i s' m') ∨
    (∃ e s' m' after, rowFailure e ∧ step s p m before = .ok (.Err e, s', m', after) ∧ MemoryOnly s s') := by
  cases inv with
  | @row i binding row out k _ _ list cursor builder context =>
    obtain ⟨after, debit, remaining⟩ := guard_positive before s.context (context ▸ poll) available
    dsimp only
    have guard := step_iterationNext s (program root l r a b n)
      (active 1#u32 (.Number binding) row) before _ _ _ _ (next_site (.Number binding) row)
    have pc : ((active 1#u32 (.Number binding) row).pc + 1#u32 : Result U32) = .ok 2#u32 := rfl
    cases builder with
    | record_refused recorded kept limited =>
      have refused := next_record_refused s _ (program root l r a b n)
        (active 2#u32 (.Number binding) row) (active 2#u32 (.Number binding) row) (IntervalLowering.site root)
        (IntervalLowering.point l r) 0#u32 0#u32 (.Constant 2#u32)
        (.Number n) row _ _ _ _ _ point_at (literal_read _ clone) rfl (top row) (record_failed row list recorded)
      exact .inr ⟨_, _, _, after, limited, outlined_admitted guard debit pc rfl refused, kept⟩
    | @more i out nextOut _ charged recorded kept tail =>
      have projected := congrArg Evaluation.context kept
      have sameContext : charged.context = s.context := projected
      obtain ⟨item, queued, encodes, same, next, nextCursor⟩ := cursor (.List nextOut)
      have move := next_bind s charged (program root l r a b n)
        (active 2#u32 (.Number binding) row) (active 2#u32 (.Number binding) row) (active 2#u32 (.Number item) queued)
        (IntervalLowering.site root) (IntervalLowering.point l r) 0#u32 0#u32 (.Constant 2#u32)
        (.Number n) (.Number item) row _ queued _ _ _
        point_at (literal_read _ clone) rfl (top row) (record_ok row list recorded)
        next (next_binding _ _ _ _)
      exact .inl ⟨_, _, after, outlined_admitted guard debit pc rfl move, remaining, kept,
        .row (by simpa only [Int.add_sub_cancel] using encodes) same nextCursor tail (sameContext.trans context)⟩
    | @last out next _ charged final collection recorded finished kept returned =>
      let changed : Iteration := {row with result := .List next}
      have finish : changed.finish charged root.span = .ok (.Ok value, final) := by
        change next.finish charged root.span (toStr "for") = _
        exact returned ▸ finished
      have done := next_complete s charged final (program root l r a b n)
        (active 2#u32 (.Number binding) row) (active 2#u32 (.Number binding) row) (closed 2#u32 .Null) (closed 2#u32 value)
        (IntervalLowering.site root) (IntervalLowering.point l r) 0#u32 0#u32 (.Constant 2#u32)
        (.Number n) value row changed changed _ _ _ (alloc.vec.Vec.new _)
        point_at (literal_read _ clone) rfl (top row) (record_ok row list recorded)
        (cursor _) (lib.pop changed) (clear_binding _ _) finish (store_result _ _)
      exact .inl ⟨_, _, after, outlined_admitted guard debit pc rfl done, remaining, kept, .done ⟨collection, returned⟩⟩
    | @finish_refused out next _ charged final e recorded finished kept limited =>
      let changed : Iteration := {row with result := .List next}
      have finish : changed.finish charged root.span = .ok (.Err e, final) := by
        exact finished
      have done := next_finish_refused s charged final (program root l r a b n)
        (active 2#u32 (.Number binding) row) (active 2#u32 (.Number binding) row) (closed 2#u32 .Null)
        (IntervalLowering.site root) (IntervalLowering.point l r) 0#u32 0#u32 (.Constant 2#u32)
        (.Number n) e row changed changed _ _ _ (alloc.vec.Vec.new _)
        point_at (literal_read _ clone) rfl (top row) (record_ok row list recorded)
        (cursor _) (lib.pop changed) (clear_binding _ _) finish
      exact .inr ⟨_, _, _, after, limited, outlined_admitted guard debit pc rfl done, kept⟩

theorem rows (lib : StackAccess) (clone : CloneNumber n) (text : PowerDiagnostics.Text)
    (s : Evaluation) (poll : EvaluationContext.is_cancelled s.context = .ok false)
    (value : Value) (rowFailure : Failure → Prop) (remaining : Nat) (m : Machine) (budget : StepBudget)
    (ready : Invariant n root.span value rowFailure s.context remaining s m) :
    let p := program root l r a b n
    ∃ result final, IntervalRun.ResultOfRows p 0#u32 0#u32 (.Constant 2#u32) rowFailure ⟨s, m, budget⟩ remaining value result ∧
      run_next.answer s p m budget = .ok (result, final) ∧
      MemoryOnly s final ∧ (result = .Ok value → remaining ≤ budget.remaining.val ∧ ∃ c, value = .List c) := by
  apply IntervalRun.rows _ _ _ _ _ text (Invariant n root.span value rowFailure s.context) value (∃ c, value = .List c)
      ?_ ?_ ?_ (row_steps lib clone s.context poll value rowFailure) remaining s m budget ready
  · intro i current m inv
    cases inv with
    | row _ _ _ _ context => exact context ▸ poll
  · intro current m inv
    cases inv with
    | done list =>
      exact ⟨IntervalLowering.site root, 3#u32, closed 3#u32 .Null, finish_site value, rfl, close_take value, list⟩
  · intro i current m inv
    cases inv with
    | row =>
      exact ⟨IntervalLowering.site root, toStr "for", next_site _ _, rfl⟩

private theorem read_start (clone : CloneNumber a) :
    (machine 1#u32 (vector [.Null, .Null, .Null]) (alloc.vec.Vec.new _)).read
      (program root l r a b n) (.Constant 0#u32) =
    .ok (.Number a, machine 1#u32 (vector [.Null, .Null, .Null]) (alloc.vec.Vec.new _)) :=
  read_constant _ _ _ _ (index_vector _ _ rfl rfl) clone

private theorem read_end (clone : CloneNumber b) :
    (machine 1#u32 (vector [.Null, .Null, .Null]) (alloc.vec.Vec.new _)).read
      (program root l r a b n) (.Constant 1#u32) =
    .ok (.Number b, machine 1#u32 (vector [.Null, .Null, .Null]) (alloc.vec.Vec.new _)) :=
  read_constant _ _ _ _ (index_vector _ _ rfl rfl) clone

theorem begin (start : CloneNumber a) (endValue : CloneNumber b) (s : Evaluation) (before after : StepBudget)
    (spent : before.spend_step s.context = .ok (.Ok (), after))
    (opened queued : Iteration) (item : Value)
    (op : LinearIntervalExtract.eval.source_eval.open_iteration (IntervalLowering.point l r)
      (toStr "for") (.Number a) (some (r.span, .Number b)) = .ok (.Ok opened))
    (next : opened.next = .ok (some item, queued)) :
    step s (program root l r a b n) initial before =
      .ok (.Ok .Continue, s, active 1#u32 item queued, after) := by
  have move := begin_firstRow s (program root l r a b n)
    (machine 1#u32 (vector [.Null, .Null, .Null]) (alloc.vec.Vec.new _)) _ _
    (machine 1#u32 (vector [.Null, item, .Null]) (alloc.vec.Vec.new _))
    (IntervalLowering.site root) (IntervalLowering.point l r) 0#u32 0#u32 (.Constant 0#u32)
    (.Number a) item (some (r.span, .Number b)) opened queued (vector [queued])
    point_at (read_start start) ⟨.Number b, read_end endValue, rfl⟩ (toStr "for") rfl op next
    (initial_binding _ _) (pushed _)
  exact outlined_admitted (step_beginIteration _ _ _ _ _ _ _ _ begin_site)
    spent (pc := 1#u32) rfl rfl move

theorem evaluate_refused (start : CloneNumber a) (endValue : CloneNumber b) (s : Evaluation)
    (steps : Usize) (positive : 0 < steps.val) (failure : Failure)
    (poll : EvaluationContext.is_cancelled s.context = .ok false)
    (refused : LinearIntervalExtract.eval.source_eval.open_iteration (IntervalLowering.point l r)
      (toStr "for") (.Number a) (some (r.span, .Number b)) = .ok (.Err failure)) :
    evaluate.answer s (program root l r a b n) steps = .ok (.Err failure, s) := by
  let first : StepBudget := ⟨steps⟩
  obtain ⟨budget, spent, _⟩ := guard_positive first s.context poll positive
  have stopped := begin_open_refused s (program root l r a b n)
    (machine 1#u32 (vector [.Null, .Null, .Null]) (alloc.vec.Vec.new _)) _ _
    (IntervalLowering.site root) (IntervalLowering.point l r) 0#u32 0#u32 (.Constant 0#u32)
    (.Number a) (some (r.span, .Number b)) failure point_at (read_start start)
    ⟨.Number b, read_end endValue, rfl⟩ (toStr "for") rfl refused
  rw [IntervalRun.run_start _ _ _ _ steps (initial_three rfl) (initial_budget steps)]
  exact IntervalRun.run_stop _ _ _ _ _ _ _
    (outlined_admitted (step_beginIteration _ _ _ _ _ _ _ _ begin_site)
      spent (pc := 1#u32) rfl rfl stopped)

theorem evaluate_cancelled (s : Evaluation) (steps : Usize)
    (poll : EvaluationContext.is_cancelled s.context = .ok true) :
    evaluate.answer s (program root l r a b n) steps = .ok (.Err (.Runtime .Cancelled), s) := by
  rw [IntervalRun.run_start _ _ _ _ steps (initial_three rfl) (initial_budget steps)]
  apply IntervalRun.run_stop _ _ _ initial _ ⟨steps⟩
  change step s (program root l r a b n) initial ⟨steps⟩ = _
  rw [step_beginIteration s (program root l r a b n) initial _ _ _ _ _ begin_site]
  have refused : LinearIntervalExtract.eval.source_eval.step_refusal .Cancelled
      (IntervalLowering.site root) (program root l r a b n) =
        .ok (.Runtime .Cancelled) := rfl
  simp only [afterOutlined, guard _ _ true poll, ite_true, Std.bind_ok, Std.uncurry_apply_pair, refused]

def InitialExhausted (p : LinearProgram) (s : Evaluation) (steps : Usize) (site : LinearIntervalExtract.eval.linear.Site) : Prop :=
  ∃ m, Machine.new p (.new _) = .ok m ∧
    instructionAt p m (.Outlined (.BeginIteration 0#u32 (.Constant 0#u32) 0#u32)) site ∧
    (⟨steps⟩ : StepBudget).spend_step s.context = .ok (.Err .Limit, ⟨steps⟩)

theorem initial_exhausted (s : Evaluation) (steps : Usize)
    (poll : EvaluationContext.is_cancelled s.context = .ok false) (empty : steps.val = 0) :
    InitialExhausted (program root l r a b n) s steps (IntervalLowering.site root) :=
  ⟨initial, initial_three rfl, begin_site, guard_exhausted ⟨steps⟩ s.context poll empty⟩

theorem evaluate_initial_exhausted (text : PowerDiagnostics.Text) (s : Evaluation) (steps : Usize)
    (poll : EvaluationContext.is_cancelled s.context = .ok false) (empty : steps.val = 0) :
    evaluate.answer s (program root l r a b n) steps =
      .ok (.Err (exhausted (IntervalLowering.site root) (toStr "for")), s) := by
  rw [IntervalRun.run_start _ _ _ _ steps (initial_three rfl) (initial_budget steps)]
  apply IntervalRun.run_stop _ _ _ initial _ ⟨steps⟩
  change step s (program root l r a b n) initial ⟨steps⟩ = _
  rw [step_beginIteration s (program root l r a b n) initial _ _ _ _ _ begin_site]
  simp only [afterOutlined, guard_exhausted ⟨steps⟩ s.context poll empty, Std.bind_ok,
    Std.uncurry_apply_pair, refusal_limit text (IntervalLowering.site root) (program root l r a b n)
      (toStr "for") rfl]

theorem evaluate_opened (lib : StackAccess) (start : CloneNumber a) (endValue : CloneNumber b)
    (body : CloneNumber n) (text : PowerDiagnostics.Text)
    (abs : BoundaryCallerPremises.UnsignedAbsPremise feelite.core.num.I64.unsigned_abs)
    (s : Evaluation) (poll : EvaluationContext.is_cancelled s.context = .ok false)
    (steps : Usize) (positiveSteps : 0 < steps.val)
    (value : Value) (rowFailure : Failure → Prop) (lo hi : I64) (out : ListBuilder)
    (left : LinearIntervalExtract.eval.iteration_endpoint l.span (toStr "for") a = .ok (.Ok lo))
    (right : LinearIntervalExtract.eval.iteration_endpoint r.span (toStr "for") b = .ok (.Ok hi))
    (ascending : lo.val ≤ hi.val) (lower : -(10 ^ 18 : Int) < lo.val) (upper : hi.val < 10 ^ 18)
    (empty : ListBuilder.new = .ok out)
    (builder : Rows n root.span value rowFailure (IntervalCursor.remainingCount lo hi) out s) :
    let p := program root l r a b n
    ∃ result final first, Machine.new p (.new _) = .ok first ∧
      IntervalRun.ResultOfRows p 0#u32 0#u32 (.Constant 2#u32) rowFailure
        ⟨s, first, ⟨steps⟩⟩ (IntervalCursor.remainingCount lo hi + 1) value result ∧
      evaluate.answer s p steps = .ok (result, final) ∧
      MemoryOnly s final ∧ (result = .Ok value → IntervalCursor.remainingCount lo hi < steps.val ∧ ∃ c, value = .List c) := by
  let opened : Iteration := ⟨.Inclusive lo hi, .List out⟩
  have op := IntervalList.open_ascending (IntervalLowering.point l r) r.span (toStr "for")
    a b lo hi out rfl left right ascending empty
  have all := IntervalCursor.inclusive_rows abs opened lo hi rfl lower upper
  have positive : 0 < IntervalCursor.remainingCount lo hi := by
    unfold IntervalCursor.remainingCount
    omega
  cases count : IntervalCursor.remainingCount lo hi with
  | zero => omega
  | succ i =>
    rw [count] at all builder
    obtain ⟨item, queued, encodes, same, next, cursor⟩ := all
    let first : StepBudget := ⟨steps⟩
    obtain ⟨budget, admitted, debit⟩ := guard_positive first s.context poll positiveSteps
    have entry := begin (root := root) (n := n) start endValue s first budget admitted opened queued (.Number item) op next
    obtain ⟨result, final, status, run, kept, successful⟩ :=
      rows (l := l) (r := r) (a := a) (b := b) lib body text s poll value rowFailure (i + 1) (active 1#u32 (.Number item) queued)
        budget (.row (by simpa only [Int.add_sub_cancel] using encodes) same cursor builder rfl)
    refine ⟨result, final, initial, initial_three rfl, ?_, ?_, kept, ?_⟩
    · exact status.prepend (program root l r a b n) 0#u32 0#u32 (.Constant 2#u32) rowFailure entry debit
    · rw [IntervalRun.run_start _ _ _ _ steps (initial_three rfl) (initial_budget steps)]
      exact (IntervalRun.run_continue _ _ _ _ _ _ entry).trans run
    · intro returned
      have facts := successful returned
      exact ⟨by change budget.remaining.val + 1 = steps.val at debit; omega, facts.2⟩

theorem named_source_refused (root source ending : Expr) (slot : Usize)
    (nameArc : OperandCall.alloc.rcs.arc.Arc Str) (last body : Number)
    (s : Evaluation) (steps : Usize) (positive : 0 < steps.val) (spelling : Str) (failure : Failure)
    (poll : EvaluationContext.is_cancelled s.context = .ok false)
    (width : slot.val ≤ U32.max)
    (named : LinearIntervalExtract.alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref
      alloc.alloc.Global nameArc = .ok spelling)
    (lookup : LinearIntervalExtract.eval.eval_host s source.span slot spelling = .ok (.Err failure)) :
    evaluate.answer s (IntervalLowering.namedProgram root source ending slot nameArc last body) steps =
      .ok (.Err failure, s) := by
  let p := IntervalLowering.namedProgram root source ending slot nameArc last body
  let m := machine 0#u32 (vector [.Null, .Null, .Null, .Null]) (alloc.vec.Vec.new _)
  let first : StepBudget := ⟨steps⟩
  have initialized : Machine.new p (.new _) = .ok m := IntervalMachine.initial
  have cast : UScalar.cast .Usize (UScalar.cast .U32 slot) = slot := by
    apply UScalar.eq_of_val_eq
    rw [U32.cast_Usize_val_eq, UScalar.cast_val_mod_pow_of_inBounds_eq]
    exact width.trans_lt (by rw [U32.max_eq]; decide)
  obtain ⟨after, spent, _⟩ := guard_positive first s.context poll positive
  have loaded : instructionAt p m (.Input 1#u32 (UScalar.cast .U32 slot) 0#u32)
      ⟨source.span, .Static (toStr "evaluate")⟩ :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  rw [IntervalRun.run_start _ _ _ _ steps initialized (initial_budget steps)]
  exact IntervalRun.input_refused s p m first after _ _ _ _ 1#u32 nameArc spelling failure
    loaded spent rfl (index_vector _ _ rfl rfl) named (by rw [cast]; exact lookup)


end
end Feelite.IntervalLiteralRun
