import IntervalRowValue
import IntegerBoundary
import IntervalEndpoints
import IntervalBoundaryInstructions
import IntervalBuilder
import ExactStack

open Aeneas Aeneas.Std

namespace Feelite.IntervalDispatch

open OutcomeCall.syntax.ast (Expr IterationBinding)
open OperandCall.value (Value)
open feelite.number (Number)
open LinearIntervalExtract.eval.linear (LinearProgram Lower IterationSite Site Operand)
open LinearIntervalExtract.eval.source_eval (Machine Iteration run_next step open_iteration step_outlined)
open LinearIntervalExtract.eval.state (StepBudget)
open PowerBudgetExtract.eval.state (Evaluation)
open IntervalInstructions
open IntervalEndpoints (Endpoint)

noncomputable section

def Checks.beginFor : Prop :=
  (∀ (root left right body : Expr) (a b n : Number),
    root.kind = .Iteration .For (.mk left (some right)) body →
    left.kind = .Number a → right.kind = .Number b → body.kind = .Number n →
    (let scope : LinearIntervalExtract.eval.linear.Scope := ⟨1#u32, .Local⟩;
      LinearIntervalExtract.alloc.vec.Vec.pop alloc.alloc.Global (IntervalMachine.vector [scope]) =
        .ok (some scope, alloc.vec.Vec.new _)) →
    (∀ x ∈ [a, b, n], RestatementView.IsNarrow x ∨ RestatementView.WideCopyValue) →
    RestatementView.Run (RestatementView.NumberCloneReturns a ∧ RestatementView.NumberCloneReturns b ∧
      RestatementView.NumberCloneReturns n) (LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩)
      (· = IntervalLowering.program root left right a b n)) ∧
  (∀ (root left right body : Expr) (slot : Usize) (nameArc : OperandCall.alloc.rcs.arc.Arc Str) (b n : Number),
    root.kind = .Iteration .For (.mk left (some right)) body →
    left.kind = .Host slot nameArc → right.kind = .Number b → body.kind = .Number n →
    LinearIntervalExtract.alloc.rcs.arc.Arc.Insts.CoreCloneClone.clone
      LinearIntervalExtract.alloc.alloc.Global.Insts.CoreAllocAllocatorClone nameArc = .ok nameArc →
    (let scope : LinearIntervalExtract.eval.linear.Scope := ⟨2#u32, .Local⟩;
      LinearIntervalExtract.alloc.vec.Vec.pop alloc.alloc.Global (IntervalMachine.vector [scope]) =
        .ok (some scope, alloc.vec.Vec.new _)) →
      (∀ x ∈ [b, n], RestatementView.IsNarrow x ∨ RestatementView.WideCopyValue) →
      RestatementView.Run (RestatementView.NumberCloneReturns b ∧ RestatementView.NumberCloneReturns n)
        (LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩) (· = IntervalLowering.namedProgram root left right slot nameArc b n))

private theorem cloneNumber (n : Number) (content : RestatementView.IsNarrow n ∨ RestatementView.WideCopyValue) :
    RestatementView.Run (RestatementView.NumberCloneReturns n)
      (LinearIntervalExtract.number.Number.Insts.CoreCloneClone.clone n) (· = n) := by
  cases n with
  | Narrow n =>
    rw [show LinearIntervalExtract.number.Number.Insts.CoreCloneClone.clone (.Narrow n) =
      .ok (.Narrow n) from ExactStack.copy (.Narrow n)]
    exact ⟨fun _ h => (Result.ok_injective h).symm, fun _ => ⟨_, rfl⟩⟩
  | Wide p =>
    exact ExactStack.copy (.Wide p) (content.resolve_left (fun h => h))

private theorem runBind {α β : Type} {A B : Prop} {x : α}
    {m : Result α} {next : α → Result β} {post : β → Prop}
    (first : RestatementView.Run A m (· = x))
    (rest : RestatementView.Run B (next x) post) :
    RestatementView.Run (A ∧ B) (Std.bind m next) post := by
  constructor
  · intro r returned
    obtain ⟨v, hv, result⟩ := NumberStorageProof.bind_returned returned
    cases first.1 v hv
    exact rest.1 r result
  · rintro ⟨a, b⟩
    obtain ⟨v, hv⟩ := first.2 a
    cases first.1 v hv
    obtain ⟨r, hr⟩ := rest.2 b
    exact ⟨r, by rw [hv, Std.bind_ok, hr]⟩

private theorem runCopy {α β : Type} {A : Prop} {x : α}
    {m : Result α} {finish : α → β}
    (first : RestatementView.Run A m (· = x)) :
    RestatementView.Run A (Std.bind m fun v => .ok (finish v)) (· = finish x) := by
  simpa only [and_true] using
    runBind first (B := True) (next := fun v => .ok (finish v))
      ⟨fun _ h => (Result.ok_injective h).symm, fun _ => ⟨_, rfl⟩⟩

theorem beginFor : Checks.beginFor := by
  constructor
  · intro root left right body a b n kind lhs rhs literal pop content
    rw [IntervalLowering.literal_range_effect root left right body a b n kind lhs rhs literal pop]
    exact runBind (cloneNumber a (content a (by simp)))
      (runBind (cloneNumber b (content b (by simp)))
        (runCopy (cloneNumber n (content n (by simp)))))
  · intro root left right body slot nameArc b n kind lhs rhs literal shared pop content
    rw [IntervalLowering.named_source_effect root left right body slot nameArc b n kind lhs rhs literal shared pop]
    exact runBind (cloneNumber b (content b (by simp)))
      (runCopy (cloneNumber n (content n (by simp))))

theorem input_refused (s : Evaluation) (p : LinearProgram)
    (m : Machine) (before after : StepBudget) (site : Site) (dest slot key pc : U32)
    (nameArc : OperandCall.alloc.rcs.arc.Arc Str) (spelling : Str) (failure : Failure)
    (loaded : instructionAt p m (.Input dest slot key) site)
    (admitted : before.spend_step s.context = .ok (.Ok (), after))
    (offset : (m.pc + 1#u32 : Result U32) = .ok pc)
    (stored : IntervalMachine.Index p.names key = .ok nameArc)
    (named : LinearIntervalExtract.alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref
      alloc.alloc.Global nameArc = .ok spelling)
    (lookup : LinearIntervalExtract.eval.eval_host s site.span (UScalar.cast .Usize slot) spelling =
      .ok (.Err failure)) :
    run_next.answer s p m before = .ok (.Err failure, s) :=
  IntervalRun.input_refused s p m before after site dest slot key pc nameArc spelling failure
    loaded admitted offset stored named lookup

theorem first
    (abs : BoundaryCallerPremises.UnsignedAbsPremise feelite.core.num.I64.unsigned_abs)
    (point : IterationSite)
    (last : feelite.diagnostic.Span) (operation : Str)
    (a b : Number) (lo hi : I64)
    (kind : point.kind = .For)
    (left : LinearIntervalExtract.eval.iteration_endpoint point.source operation a = .ok (.Ok lo))
    (right : LinearIntervalExtract.eval.iteration_endpoint last operation b = .ok (.Ok hi))
    (order : lo.val ≤ hi.val) (low : -(10 ^ 18 : Int) < lo.val) (high : hi.val < 10 ^ 18) :
    ∃ row item queued next,
      open_iteration point operation (.Number a) (some (last, .Number b)) = .ok (.Ok (some row)) ∧
      row.next = .ok (some (.Number item), queued) ∧ IntervalCursor.Encodes item lo.val ∧ IntervalCursor.Exact item lo ∧
      queued.cursor = .Inclusive next hi ∧ next.val = lo.val + 1 ∧
      queued.result = .List IntervalBuilder.empty := by
  obtain ⟨item, queued, next, meaning, built, bumped, cursor, result, read⟩ :=
    IntervalCursor.advance abs ⟨.Inclusive lo hi, .List IntervalBuilder.empty⟩ lo hi rfl low high order
  exact ⟨_, item, queued, next, IntervalList.open_ascending point last operation a b lo hi _
    kind left right order IntervalBuilder.initial, read, meaning,
    IntervalCursor.exact_value abs lo item built, cursor, bumped, result⟩

def Checks.source : Prop :=
  ∀ (s : Evaluation) (p : LinearProgram) (m afterSource : Machine)
    (site : Site) (point : IterationSite) (dest id : U32) (operand : Operand) (value : Value),
    iterationAt p id point → m.read p operand = .ok (value, afterSource) →
    step_outlined s p m site (.BeginIteration dest operand id) = (do
      let operation ← site.operation.text p
      LinearIntervalExtract.eval.source_eval.begin_iteration.with_source operation s p afterSource site point dest value)

theorem source : Checks.source := by
  intro s p m afterSource site point dest id operand value located read
  unfold iterationAt at located
  simp only [step_outlined.operation_eq, step_outlined.with_labels,
    LinearIntervalExtract.eval.source_eval.begin_iteration.with_source, lift, located, read, Std.bind_ok, Std.uncurry_apply_pair]

def Checks.named : Prop :=
  ∀ (lower next : Lower) (loop : Expr) (binding : IterationBinding) (body : Expr)
    (s : Evaluation) (p : LinearProgram) (m : Machine) (site : Site) (dest id : U32) (operand : Operand),
    loop.kind = .Iteration .For binding body →
    Lower.operation lower loop = .ok (site.operation, next) →
    step_outlined s p m site (.BeginIteration dest operand id) =
      step_outlined.with_labels (toStr "for") s p m site (.BeginIteration dest operand id)

theorem named : Checks.named := by
  intro lower next loop binding body s p m site dest id operand kind lowered
  simp only [Lower.operation, kind, LinearIntervalExtract.eval.iteration_operation, Std.bind_ok,
    Result.ok.injEq, Prod.mk.injEq] at lowered
  rw [step_outlined.operation_eq, ← lowered.1]
  simp only [LinearIntervalExtract.eval.linear.Operation.text, Std.bind_ok]

def Checks.dispatch : Prop :=
  ∀ (_text : PowerDiagnostics.Text) (_ints : feelite.Feelite.IntegerProjectionPremises.Contracts)
    (_abs : BoundaryCallerPremises.UnsignedAbsPremise feelite.core.num.I64.unsigned_abs)
    (s : Evaluation) (p : LinearProgram) (operation : Str) (m afterSource afterEnd : Machine)
    (site : Site) (point : IterationSite) (dest id : U32) (sourceOperand endOperand : LinearIntervalExtract.eval.linear.Operand)
    (endSite : feelite.diagnostic.Span) (a b : Value)
    (_slot : iterationAt p id point) (_kind : point.kind = .For)
    (_ending : point.end = some (endSite, endOperand))
    (_sourceRead : m.read p sourceOperand = .ok (a, afterSource))
    (_endRead : afterSource.read p endOperand = .ok (b, afterEnd))
    (_install : ∀ (item : Value) (queued : LinearIntervalExtract.eval.source_eval.Iteration),
      ∃ bound rows, afterEnd.write point.binding item = .ok bound ∧
        alloc.vec.Vec.push bound.iterations queued = .ok rows),
    IntervalOpen.ReadsEndpoints point.source endSite operation a b →
    ∃ result, IntervalEndpoints.Opened point.source endSite operation a b result ∧
      match result with
      | .Err e =>
        step_outlined.with_labels operation s p m site (.BeginIteration dest sourceOperand id) =
          .ok (.Err e, s, afterEnd)
      | .Ok none =>
        step_outlined.with_labels operation s p m site (.BeginIteration dest sourceOperand id) = (do
          let written ← afterEnd.write dest .Null
          .ok (.Ok (), s, {written with pc := point.done}))
      | .Ok (some row) =>
        ∃ (lo hi next : I64) (n : Number) (queued : Iteration) (bound : Machine) (rows : alloc.vec.Vec Iteration),
          row.cursor = .Inclusive lo hi ∧ IntervalCursor.Encodes n lo.val ∧ IntervalCursor.Exact n lo ∧
          next.val = lo.val + 1 ∧ queued.cursor = .Inclusive next hi ∧ queued.result = row.result ∧
          afterEnd.write point.binding (.Number n) = .ok bound ∧
          alloc.vec.Vec.push bound.iterations queued = .ok rows ∧
          step_outlined.with_labels operation s p m site (.BeginIteration dest sourceOperand id) =
            .ok (.Ok (), s, {bound with iterations := rows})

theorem dispatch : Checks.dispatch := by
  intro text ints abs s p operation m afterSource afterEnd site point dest id sourceOperand endOperand endSite a b slot kind ending sourceRead endRead install reads
  obtain ⟨result, ran, spec⟩ := IntervalEndpoints.opened text ints point endSite operation a b kind reads
  have endpoints : match point.end with
      | none => (some (endSite, b) : Option (feelite.diagnostic.Span × Value)) = none ∧
        afterEnd = afterSource
      | some (loc, op) => ∃ last, afterSource.read p op = .ok (last, afterEnd) ∧
        some (endSite, b) = some (loc, last) := by
    rw [ending]
    exact ⟨b, endRead, rfl⟩
  refine ⟨result, spec, ?_⟩
  cases result with
  | Err e =>
    exact begin_open_refused_labels s p m afterSource afterEnd site point dest id sourceOperand a _
      e slot sourceRead endpoints operation ran
  | Ok opened =>
    cases opened with
    | none =>
      exact begin_null_labels s p m afterSource afterEnd site point dest id sourceOperand a _
        slot sourceRead endpoints operation ran
    | some row =>
      have initialized : ∃ lo hi, row = ⟨.Inclusive lo hi, .List IntervalBuilder.empty⟩ ∧
          IntervalEndpoints.permitted lo.val ∧ IntervalEndpoints.permitted hi.val ∧ lo.val ≤ hi.val := by
        cases a <;> cases b <;>
          simp only [IntervalEndpoints.Opened, core.result.Result.Ok.injEq, reduceCtorEq,
            and_false, exists_false, false_or, or_false] at spec
        obtain ⟨lo, hi, left, right, asc, eq⟩ := spec
        exact ⟨lo, hi, by simpa only [Option.some.injEq] using eq, left.2, right.2, asc⟩
      obtain ⟨lo, hi, rowEq, loBound, hiBound, ascending⟩ := initialized
      have position : row.cursor = .Inclusive lo hi := by rw [rowEq]
      obtain ⟨n, queued, next, encodes, built, bumped, atNext, same, readNext⟩ :=
        IntervalCursor.advance abs row lo hi position loBound.1 hiBound.2 ascending
      obtain ⟨bound, rows, write, pushed⟩ := install (.Number n) queued
      exact ⟨lo, hi, next, n, queued, bound, rows, position, encodes,
        IntervalCursor.exact_value abs lo n built, bumped, atNext, same, write, pushed,
        begin_firstRow_labels s p m afterSource afterEnd bound site point dest id sourceOperand a (.Number n)
          _ row queued rows slot sourceRead endpoints operation ran readNext write pushed⟩

def Checks.dispatchFromWords : Prop :=
  ∀ (_text : PowerDiagnostics.Text) (_calls : IntegerBoundary.Calls)
    (_abs : BoundaryCallerPremises.UnsignedAbsPremise feelite.core.num.I64.unsigned_abs)
    (s : Evaluation) (p : LinearProgram) (operation : Str) (m afterSource afterEnd : Machine)
    (site : Site) (point : IterationSite) (dest id : U32) (sourceOperand endOperand : LinearIntervalExtract.eval.linear.Operand)
    (endSite : feelite.diagnostic.Span) (a b : Value)
    (_slot : iterationAt p id point) (_kind : point.kind = .For)
    (_ending : point.end = some (endSite, endOperand))
    (_sourceRead : m.read p sourceOperand = .ok (a, afterSource))
    (_endRead : afterSource.read p endOperand = .ok (b, afterEnd))
    (_install : ∀ (item : Value) (queued : LinearIntervalExtract.eval.source_eval.Iteration),
      ∃ bound rows, afterEnd.write point.binding item = .ok bound ∧
        alloc.vec.Vec.push bound.iterations queued = .ok rows),
    IntervalOpen.ReadsEndpoints point.source endSite operation a b →
    ∃ result, IntervalEndpoints.Opened point.source endSite operation a b result ∧
      match result with
      | .Err e =>
        step_outlined.with_labels operation s p m site (.BeginIteration dest sourceOperand id) =
          .ok (.Err e, s, afterEnd)
      | .Ok none =>
        step_outlined.with_labels operation s p m site (.BeginIteration dest sourceOperand id) = (do
          let written ← afterEnd.write dest .Null
          .ok (.Ok (), s, {written with pc := point.done}))
      | .Ok (some row) =>
        ∃ (lo hi next : I64) (n : Number) (queued : Iteration) (bound : Machine) (rows : alloc.vec.Vec Iteration),
          row.cursor = .Inclusive lo hi ∧ IntervalCursor.Encodes n lo.val ∧ IntervalCursor.Exact n lo ∧
          next.val = lo.val + 1 ∧ queued.cursor = .Inclusive next hi ∧ queued.result = row.result ∧
          afterEnd.write point.binding (.Number n) = .ok bound ∧
          alloc.vec.Vec.push bound.iterations queued = .ok rows ∧
          step_outlined.with_labels operation s p m site (.BeginIteration dest sourceOperand id) =
            .ok (.Ok (), s, {bound with iterations := rows})

theorem dispatchFromWords : Checks.dispatchFromWords :=
  fun x0 kernel =>
    dispatch x0 (IntegerBoundary.contracts kernel)

end
end Feelite.IntervalDispatch

#print axioms Feelite.IntervalDispatch.beginFor
#print axioms Feelite.IntervalDispatch.source
#print axioms Feelite.IntervalDispatch.named
#print axioms Feelite.IntervalDispatch.dispatch
#print axioms Feelite.IntervalDispatch.dispatchFromWords
