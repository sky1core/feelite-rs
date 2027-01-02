import IndexOperand
import IndexLowering
import IndexRun
import IndexLiteralRun
import ExactStack

namespace Feelite.IndexPreparedRun

open Aeneas Aeneas.Std
open OperandCall.value (Value)
open PowerBudgetExtract.eval.state (Evaluation)
open PowerBudgetExtract.evaluation_context (EvaluationContext)
open OutcomeCall.syntax.ast (Expr ParsedTree)
open LinearIndexExtract.eval.linear (LinearProgram SelectionSite Site)
open LinearIndexExtract.eval.source_eval (Machine evaluate run_next step_refusal)
open IndexLiteralRun (stepLimit visit_run)
open RestatementView (Run)
open feelite.diagnostic (Span)
open OrderingEvaluation (Key OperandShape Reads SharedCopy ValueCopyReturns ValueCopyContent readName missing)
open IndexLowering (IndexShape SelectorScopePop program)
open IndexInstructions (instructionAt selectionAt)
open IndexRun (read_item zero_base write_and_finish)
open OrderingEvaluation (run_of_eq run_returns)

noncomputable section

private theorem first_item {T : Type} (x : T) (xs : List T) (bound : (x :: xs).length ≤ Usize.max) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T)
      (alloc.vec.Vec.from (x :: xs) bound) (UScalar.cast .Usize 0#u32) = .ok x := by
  have zero : (UScalar.cast .Usize 0#u32).val = 0 := by
    rw [U32.cast_Usize_val_eq]
    scalar_tac
  change Slice.index_usize (alloc.vec.Vec.from (x :: xs) bound).slice (UScalar.cast .Usize 0#u32) = _
  rw [Slice.index_usize, Slice.getElem?_Usize_eq]
  change (match (alloc.vec.Vec.from (x :: xs) bound).val[(UScalar.cast .Usize 0#u32).val]? with
    | none => Result.fail .arrayOutOfBounds | some v => Result.ok v) = _
  rw [alloc.vec.Vec.from_val, zero]
  rfl

theorem slot_round_trip (slot : Usize) (fit : slot.val ≤ U32.max) :
    UScalar.cast .Usize (UScalar.cast .U32 slot) = slot := by
  apply UScalar.eq_of_val_eq
  rw [U32.cast_Usize_val_eq, UScalar.cast_val_mod_pow_of_inBounds_eq]
  scalar_tac

theorem receiver_missing (text : PowerDiagnostics.Text) (s : Evaluation) (steps : Usize)
    (root l r : Expr) (slot : Usize) (key : Key) (spelling : Str) (right : OperandShape)
    (fit : slot.val ≤ U32.max)
    (active : EvaluationContext.is_cancelled s.context = .ok false)
    (named : readName key = .ok spelling) (absent : Reads s.input slot none) :
    evaluate.answer s (program root l r (.input slot key) right) steps =
      IndexLiteralRun.visit steps s l.span (toStr "evaluate") (fun _ => .ok (.Err (.SemanticStop (missing l.span spelling)), s)) := by
  let p := program root l r (.input slot key) right
  let site : Site := ⟨l.span, .Static (toStr "evaluate")⟩
  have run := IndexRun.receiver_missing text s p steps site 1#u32 (UScalar.cast .U32 slot) 0#u32 spelling
    (by
      intro m pc
      simp only [p, site, instructionAt, pc, program, IndexLowering.code, List.cons_append, first_item, and_self])
    active (by simp only [p, program, OperandShape.names, List.cons_append, first_item, bind_tc_ok, named])
    (by rwa [slot_round_trip slot fit])
  rw [run]
  unfold IndexLiteralRun.visit
  cases ready : Usize.checked_sub steps 1#usize
  · simp [IndexLiteralRun.step_limit text p site (toStr "evaluate") rfl, site]
  · rfl

theorem null_receiver (text : PowerDiagnostics.Text) (s : Evaluation) (steps : Usize) (root l r : Expr) (right : OperandShape)
    (active : EvaluationContext.is_cancelled s.context = .ok false) :
    evaluate.answer s (program root l r .null right) steps =
      IndexLiteralRun.visit steps s root.span (toStr "[") (fun _ => .ok (.Ok .Null, s)) := by
  let p := program root l r .null right
  let site := p.origin
  let point : SelectionSite := ⟨l.span, r.span,
    if right.names.isEmpty then 2#u32 else 3#u32⟩
  obtain ⟨m, made, pc, base, registers, _, _⟩ := IndexRun.initial_machine p
  have start : instructionAt p m (.Outlined (.BeginIndex 0#u32 (.Constant 0#u32) 0#u32)) site := by
    unfold instructionAt
    rw [pc]
    cases right <;> exact ⟨first_item .., first_item ..⟩
  have row : selectionAt p 0#u32 point := by
    cases right <;> apply read_item <;>
      simp only [p, program, point, alloc.vec.Vec.from_val, List.getElem?_cons_zero,
        show (0#u32).val = 0 by scalar_tac, Option.some.injEq, SelectionSite.mk.injEq,
        true_and, OperandShape.names, List.isEmpty_nil, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] <;>
      apply UScalar.eq_of_val_eq <;>
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq] <;> simp [IndexLowering.code]
  have advance : (m.pc + 1#u32 : Result U32) = .ok 1#u32 := by rw [pc]; rfl
  have lit : Machine.read {m with pc := 1#u32} p (.Constant 0#u32) =
      .ok (.Null, {m with pc := 1#u32}) := by
    apply IndexInstructions.read_literal
    · cases right <;> exact first_item ..
    · rfl
  have zero : UScalar.cast .Usize 0#u32 = 0#usize := by
    apply UScalar.eq_of_val_eq
    rw [U32.cast_Usize_val_eq]
    scalar_tac
  have offset : (m.base + UScalar.cast .Usize 0#u32 : Result Usize) = .ok 0#usize := by
    rw [base, zero]
    obtain ⟨i, sum, val⟩ := NumberInputs.checked
      (Usize.add_spec (x := 0#usize) (y := 0#usize) (by scalar_tac))
    rw [sum, show i = 0#usize by apply UScalar.eq_of_val_eq; scalar_tac]
  have localBound : (0#usize).val < m.registers.val.length := by
    rw [registers, List.length_replicate, U32.cast_Usize_val_eq]
    change (0#usize).val < (2#u32).val
    scalar_tac
  let written := {m with pc := 1#u32, registers := m.registers.set 0#usize .Null}
  have wrote : Machine.write {m with pc := 1#u32} 0#u32 .Null = .ok written :=
    IndexInstructions.write_temporary _ _ _ _ offset (by simpa using localBound)
  have final : IndexRun.Finishes p {written with pc := point.done} 0#u32 .Null := by
    let after := if right.names.isEmpty then 3#u32 else 4#u32
    let v := written.registers
    let cleared := {written with pc := after, registers := v.set 0#usize .Null}
    refine ⟨site, after, cleared, ?_, ?_, ?_⟩
    · cases right <;> exact ⟨read_item _ _ _ rfl, read_item _ _ _ rfl⟩
    · cases right <;> rfl
    · have valid : (0#usize).val < v.val.length := by simpa [v, written] using localBound
      have taken := IndexInstructions.take_temporary {written with pc := after} 0#u32 0#usize offset valid
      have value : v.val[(0#usize).val] = .Null := by
        exact alloc.vec.Vec.getElem_set_eq Value m.registers 0#usize .Null (by simpa using localBound)
      change Machine.take_temp {written with pc := after} 0#u32 = .ok (v.val[(0#usize).val], cleared) at taken
      rwa [value] at taken
  change evaluate.answer s p steps = _
  simp only [evaluate.answer_start, made, IndexRun.initial_budget, Std.bind_ok]
  apply visit_run text s p m steps site (toStr "[") start .beginIndex rfl active
  intro left guard
  exact IndexRun.null_receiver s p m _ written (IndexRun.initialBudget steps) ⟨left⟩ 0#u32 0#u32 1#u32
    (.Constant 0#u32) site point start guard advance row lit rfl wrote final

theorem cancelled (s : Evaluation) (steps : Usize) (root l r : Expr) (left right : OperandShape)
    (cancelled : EvaluationContext.is_cancelled s.context = .ok true) :
    evaluate.answer s (program root l r left right) steps = .ok (.Err (.Runtime .Cancelled), s) := by
  apply IndexRun.entry_cancelled s _ steps _ cancelled
  intro m pc
  have load (slot : Usize) (key : Key) :
      instructionAt (program root l r (.input slot key) right) m
        (.Input 1#u32 (UScalar.cast .U32 slot) 0#u32) ⟨l.span, .Static (toStr "evaluate")⟩ := by
    unfold instructionAt
    rw [pc]
    exact ⟨first_item .., first_item ..⟩
  cases left with
  | input slot key => exact Or.inl ⟨_, _, _, _, load slot key⟩
  | _ =>
    right
    refine ⟨⟨root.span, .Static (toStr "[")⟩, 0#u32, .Constant 0#u32, 0#u32, ?_⟩
    unfold instructionAt
    rw [pc]
    exact ⟨first_item .., first_item ..⟩

open OperandCall.value (Collection)
open BoundarySpec (Number Outcome)

abbrev oneReceiver (items : Collection Value) : alloc.vec.Vec (Collection Value) :=
  IndexRun.oneReceiver items

abbrev ReceiverPop : Prop := IndexRun.ReceiverPop

def selectedReturns : Outcome Value → Prop
  | .Ok (.Number (.Wide p)) => RestatementView.CloneReturns p
  | _ => True

private theorem selectedReturns_copy (r : Outcome Value) :
    selectedReturns r = ValueCopyReturns (match r with | .Ok value => value | .Err _ => .Null) := by
  cases r with
  | Err _ => rfl
  | Ok v => cases v <;> first | rfl | (rename_i n; cases n <;> rfl)

private def listPoint (l r : Expr) (right : OperandShape) : SelectionSite :=
  ⟨l.span, r.span,
    if right.names.isEmpty then 3#u32 else 4#u32⟩

private theorem host_point (root l r : Expr) (slot : Usize) (key : Key) (right : OperandShape) :
    selectionAt (program root l r (.input slot key) right) 0#u32 (listPoint l r right) := by
  let p := program root l r (.input slot key) right
  let point := listPoint l r right
  change selectionAt p 0#u32 point
  apply read_item
  cases right <;> simp only [p, program, point, listPoint, alloc.vec.Vec.from_val, List.getElem?_cons_zero,
    show (0#u32).val = 0 by scalar_tac, Option.some.injEq, SelectionSite.mk.injEq, true_and,
    OperandShape.names, List.isEmpty_nil, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] <;>
    apply UScalar.eq_of_val_eq <;>
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq] <;> simp [IndexLowering.code]

private theorem host_value_prefix (shared : SharedCopy)
    (text : PowerDiagnostics.Text) (s : Evaluation) (steps : Usize) (root l r : Expr)
    (slot : Usize) (key : Key) (spelling : Str) (value : Value) (right : OperandShape)
    (fit : slot.val ≤ U32.max) (active : EvaluationContext.is_cancelled s.context = .ok false)
    (named : readName key = .ok spelling) (found : Reads s.input slot (some value))
    (content : ValueCopyContent value) (positive : 0 < steps.val) :
    let p := program root l r (.input slot key) right
    ∃ (m read : Machine) (budget : LinearIndexExtract.eval.state.StepBudget),
      m.pc = 1#u32 ∧ read.pc = 2#u32 ∧ read.base = 0#usize ∧ read.registers.val.length = 3 ∧
      read.index_receivers = alloc.vec.Vec.new _ ∧
      Machine.read {m with pc := 2#u32} p (.Temp 1#u32) = .ok (value, read) ∧
      budget.remaining.val + 1 = steps.val ∧
      (∀ r, evaluate.answer s p steps = .ok r → ValueCopyReturns value) ∧
      (ValueCopyReturns value → evaluate.answer s p steps = run_next.answer s p m budget) := by
  let p := program root l r (.input slot key) right
  obtain ⟨m, made, pc, base, registers, receiverStack, _⟩ := IndexRun.initial_machine p
  let initial := IndexRun.initialBudget steps
  obtain ⟨afterInput, inputGuard, debitInput⟩ := IndexRun.admitted s initial positive active
  have input : instructionAt p m (.Input 1#u32 (UScalar.cast .U32 slot) 0#u32)
      ⟨l.span, .Static (toStr "evaluate")⟩ := by
    unfold instructionAt
    rw [pc]
    cases right <;> exact ⟨first_item .., first_item ..⟩
  have keyAt : (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Key) p.names
      (UScalar.cast .Usize 0#u32) >>= readName) = .ok spelling := by
    have loaded : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Key) p.names
        (UScalar.cast .Usize 0#u32) = .ok key := by cases right <;> exact first_item ..
    simp only [loaded, bind_tc_ok, named]
  have next : (m.pc + 1#u32 : Result U32) = .ok 1#u32 := by rw [pc]; rfl
  have width : m.registers.val.length = (3#u32).val := by
    cases right <;> rw [registers, List.length_replicate, U32.cast_Usize_val_eq] <;> rfl
  let ix := UScalar.cast .Usize 1#u32
  have receiverOffset : (m.base + ix : Result Usize) = .ok ix := by
    rw [base]
    exact zero_base 1#u32
  have receiverRoom : ix.val < m.registers.val.length := by
    rw [width, show ix.val = (1#u32).val from U32.cast_Usize_val_eq _]
    scalar_tac
  let m1 := {m with pc := 1#u32, registers := m.registers.set ix value}
  have stored : Machine.write {m with pc := 1#u32} 1#u32 value = .ok m1 :=
    IndexInstructions.write_temporary _ _ ix _ receiverOffset (by simpa using receiverRoom)
  let loaded := {m1 with pc := 2#u32, registers := m1.registers.set ix .Null}
  have loadedRoom : ix.val < m1.registers.val.length := by simpa [m1] using receiverRoom
  have load : Machine.read {m1 with pc := 2#u32} p (.Temp 1#u32) = .ok (value, loaded) := by
    have taken := IndexInstructions.take_temporary {m1 with pc := 2#u32} 1#u32 ix receiverOffset loadedRoom
    have saved : m1.registers.val[ix.val] = value :=
      alloc.vec.Vec.getElem_set_eq _ m.registers ix _ (by simpa using receiverRoom)
    change Machine.take_temp {m1 with pc := 2#u32} 1#u32 = .ok (m1.registers.val[ix.val], loaded) at taken
    rw [saved] at taken
    simpa only [Machine.read] using taken
  refine ⟨m1, loaded, afterInput, rfl, rfl, base, ?_, receiverStack, load, ?_, ?_, ?_⟩
  · simpa [loaded, m1] using width
  · exact debitInput
  · intro result ran
    have find := slot_round_trip slot fit ▸ found
    change evaluate.answer s p steps = .ok result at ran
    simp only [evaluate.answer_start, made, IndexRun.initial_budget, Std.bind_ok] at ran
    exact IndexRun.host_returned s p m initial afterInput _ 1#u32 (UScalar.cast .U32 slot)
      0#u32 1#u32 spelling value input inputGuard next keyAt find ran
  · intro returns
    have find := slot_round_trip slot fit ▸ found
    change evaluate.answer s p steps = run_next.answer s p m1 afterInput
    simp only [evaluate.answer_start, made, IndexRun.initial_budget, Std.bind_ok]
    exact IndexRun.host_then shared text s p m m1 initial afterInput _ 1#u32 (UScalar.cast .U32 slot)
      0#u32 1#u32 spelling value input inputGuard next keyAt find returns content stored

private theorem host_list_prefix (shared : SharedCopy)
    (text : PowerDiagnostics.Text) (s : Evaluation) (steps : Usize) (root l r : Expr)
    (slot : Usize) (key : Key) (spelling : Str) (items : Collection Value) (right : OperandShape)
    (fit : slot.val ≤ U32.max) (active : EvaluationContext.is_cancelled s.context = .ok false)
    (named : readName key = .ok spelling) (found : Reads s.input slot (some (.List items))) (positive : 1 < steps.val) :
    let p := program root l r (.input slot key) right
    ∃ (m : Machine) (budget : LinearIndexExtract.eval.state.StepBudget),
      m.pc = 2#u32 ∧ m.base = 0#usize ∧ m.registers.val.length = 3 ∧
      m.index_receivers = oneReceiver items ∧ selectionAt p 0#u32 (listPoint l r right) ∧
      budget.remaining.val + 2 = steps.val ∧
      evaluate.answer s p steps = run_next.answer s p m budget := by
  let p := program root l r (.input slot key) right
  let point := listPoint l r right
  obtain ⟨m1, loaded, afterInput, pc, readPc, base, width, receiverStack, load, room, _, run⟩ :=
    host_value_prefix shared text s steps root l r slot key spelling (.List items) right fit active named found trivial (by omega)
  obtain ⟨afterBegin, beginGuard, debitBegin⟩ := IndexRun.admitted s afterInput (by omega) active
  let m2 := {loaded with index_receivers := oneReceiver items}
  have beginAt : instructionAt p m1 (.Outlined (.BeginIndex 0#u32 (.Temp 1#u32) 0#u32)) p.origin := by
    unfold instructionAt
    rw [pc]
    cases right <;> exact ⟨read_item _ _ _ rfl, read_item _ _ _ rfl⟩
  have pointAt := host_point root l r slot key right
  have push : alloc.vec.Vec.push loaded.index_receivers items = .ok (oneReceiver items) := by
    rw [receiverStack]
    unfold alloc.vec.Vec.push
    rw [dite_eq_left (by simp; scalar_tac)]
    rfl
  refine ⟨m2, afterBegin, readPc, base, width, rfl, pointAt, by omega, ?_⟩
  change evaluate.answer s p steps = run_next.answer s p m2 afterBegin
  rw [run trivial]
  exact IndexRun.begin_list_then s p m1 loaded afterInput afterBegin 0#u32 0#u32 2#u32
    (.Temp 1#u32) p.origin point items (oneReceiver items) beginAt beginGuard (by rw [pc]; rfl) pointAt load rfl push

def rejectedStep (s : Evaluation) (span : Span) (operation : Str) : Outcome Value × Evaluation :=
  (.Err (.Failure (stepLimit span operation)), s)

def afterSteps (s : Evaluation) (steps : Usize) (sites : List (Span × Str)) (result : Outcome Value) :
    Outcome Value × Evaluation :=
  match sites with
  | [] => (result, s)
  | (span, operation) :: tail =>
    match steps.checked_sub 1#usize with
    | none => rejectedStep s span operation
    | some left => afterSteps s left tail result

private theorem debit_value {steps left : Usize} (sub : steps.checked_sub 1#usize = some left) :
    left.val + 1 = steps.val := by
  have spec := Usize.checked_sub_bv_spec steps 1#usize
  rw [sub] at spec
  scalar_tac

private theorem debit_empty {steps : Usize} (sub : steps.checked_sub 1#usize = none) :
    steps.val = 0 := by
  have spec := Usize.checked_sub_bv_spec steps 1#usize
  rw [sub] at spec
  scalar_tac

private theorem enough_steps (s : Evaluation) (steps : Usize) (sites : List (Span × Str)) (out : Outcome Value)
    (enough : sites.length ≤ steps.val) : afterSteps s steps sites out = (out, s) := by
  induction sites generalizing steps with
  | nil => rfl
  | cons site tail ih =>
    obtain ⟨span, operation⟩ := site
    cases debit : steps.checked_sub 1#usize with
    | none => have empty := debit_empty debit; simp at enough; omega
    | some left =>
      simp only [afterSteps, debit]
      apply ih
      have room := debit_value debit
      simp only [List.length_cons] at enough
      omega

private theorem step_exhausted (text : PowerDiagnostics.Text) (s : Evaluation) (p : LinearProgram)
    (m : Machine) (budget : LinearIndexExtract.eval.state.StepBudget) (site : Site) (op : Str)
    {ins : LinearIndexExtract.eval.linear.Instr} (atSite : instructionAt p m ins site)
    (checked : IndexLiteralRun.CheckedInstr ins) (named : site.operation.text p = .ok op)
    (active : EvaluationContext.is_cancelled s.context = .ok false) (empty : budget.remaining.val = 0) :
    run_next.answer s p m budget = .ok (rejectedStep s site.span op) := by
  have failed : budget.remaining.checked_sub 1#usize = none := by
    cases eq : budget.remaining.checked_sub 1#usize
    · rfl
    · have room := debit_value eq; omega
  have execution := visit_run text s p m budget.remaining site op atSite checked named active
    (fun _ => run_next.answer s p m budget) (fun _ _ => by cases budget; rfl)
  cases budget
  simpa only [IndexLiteralRun.visit, failed, rejectedStep, IndexRun.initialBudget] using execution

private theorem first_refused (text : PowerDiagnostics.Text) (s : Evaluation) (steps : Usize)
    (root l r : Expr) (slot : Usize) (key : Key) (right : OperandShape)
    (active : EvaluationContext.is_cancelled s.context = .ok false) (empty : steps.val = 0) :
    evaluate.answer s (program root l r (.input slot key) right) steps =
      .ok (rejectedStep s l.span (toStr "evaluate")) := by
  let p := program root l r (.input slot key) right
  let site : Site := ⟨l.span, .Static (toStr "evaluate")⟩
  obtain ⟨m, made, pc, _, _, _, _⟩ := IndexRun.initial_machine p
  have input : instructionAt p m (.Input 1#u32 (UScalar.cast .U32 slot) 0#u32) site := by
    unfold instructionAt
    rw [pc]
    cases right <;> exact ⟨first_item .., first_item ..⟩
  change evaluate.answer s p steps = _
  simp only [evaluate.answer_start, made, IndexRun.initial_budget, Std.bind_ok]
  exact step_exhausted text s p m (IndexRun.initialBudget steps) site (toStr "evaluate")
    input .input rfl active empty

private theorem short_refused {P : Prop} (shared : SharedCopy) (text : PowerDiagnostics.Text)
    (s : Evaluation) (steps : Usize) (root l r : Expr)
    (slot : Usize) (key : Key) (spelling : Str) (value : Value) (right : OperandShape)
    (fit : slot.val ≤ U32.max) (active : EvaluationContext.is_cancelled s.context = .ok false)
    (named : readName key = .ok spelling) (found : Reads s.input slot (some value))
    (content : ValueCopyContent value) (enough : P → ValueCopyReturns value)
    (out : Outcome Value) (tail : List (Span × Str)) (stopped : steps.val < 2) :
    Run P (evaluate.answer s (program root l r (.input slot key) right) steps)
      (· = afterSteps s steps ((l.span, toStr "evaluate") :: (root.span, toStr "[") :: tail) out) := by
  let p := program root l r (.input slot key) right
  cases first : steps.checked_sub 1#usize with
  | none =>
    simp only [afterSteps, first]
    exact run_of_eq (first_refused text s steps root l r slot key right active (debit_empty first))
  | some left =>
    have counted := debit_value first
    have zero : left.val = 0 := by omega
    have noMore : left.checked_sub 1#usize = none := by
      cases next : left.checked_sub 1#usize
      · rfl
      · have counted := debit_value next; omega
    obtain ⟨m, read, budget, pc, _, _, _, _, _, room, returned, run⟩ :=
      host_value_prefix shared text s steps root l r slot key spelling value right fit active named found content (by omega)
    have atBegin : instructionAt p m (.Outlined (.BeginIndex 0#u32 (.Temp 1#u32) 0#u32)) p.origin := by
      unfold instructionAt
      rw [pc]
      cases right <;> exact ⟨read_item _ _ _ rfl, read_item _ _ _ rfl⟩
    have refused := step_exhausted text s p m budget p.origin (toStr "[") atBegin .beginIndex rfl active (by omega)
    simp only [afterSteps, first, noMore]
    have finished (copy : ValueCopyReturns value) :=
      (run copy).trans refused
    exact ⟨fun r ran => Result.ok_injective (ran.symm.trans (finished (returned r ran))),
      fun premises => ⟨_, finished (enough premises)⟩⟩

private theorem selector_refused {P : Prop} (shared : SharedCopy) (text : PowerDiagnostics.Text)
    (s : Evaluation) (steps : Usize) (root l r : Expr) (slot : Usize) (key : Key) (spelling : Str)
    (items : Collection Value) (right : OperandShape) (fit : slot.val ≤ U32.max)
    (active : EvaluationContext.is_cancelled s.context = .ok false)
    (named : readName key = .ok spelling) (found : Reads s.input slot (some (.List items)))
    (first second : Usize) (leftDebit : steps.checked_sub 1#usize = some first)
    (beginDebit : first.checked_sub 1#usize = some second) (closed : second.checked_sub 1#usize = none)
    (out : Outcome Value) (tail : List (Span × Str)) :
    let site := match right with
      | .input .. => (r.span, toStr "evaluate")
      | _ => (root.span, toStr "[")
    Run P (evaluate.answer s (program root l r (.input slot key) right) steps)
      (· = afterSteps s steps ((l.span, toStr "evaluate") :: (root.span, toStr "[") :: site :: tail) out) := by
  let p := program root l r (.input slot key) right
  have firstVal := debit_value leftDebit
  have secondVal := debit_value beginDebit
  have zero := debit_empty closed
  obtain ⟨m, budget, pc, _, _, _, _, counted, run⟩ :=
    host_list_prefix shared text s steps root l r slot key spelling items right fit active named found (by omega)
  have exhausted : budget.remaining.val = 0 := by omega
  rw [run]
  cases right with
  | input selectorSlot selectorKey =>
    have atInput : instructionAt p m (.Input 2#u32 (UScalar.cast .U32 selectorSlot) 1#u32)
        ⟨r.span, .Static (toStr "evaluate")⟩ := by
      unfold instructionAt
      rw [pc]
      exact ⟨read_item _ _ _ rfl, read_item _ _ _ rfl⟩
    simp only [afterSteps, leftDebit, beginDebit, closed]
    exact run_of_eq (step_exhausted text s p m budget _ (toStr "evaluate") atInput .input rfl active exhausted)
  | _ =>
    have atIndex : instructionAt p m (.Outlined (.Index 0#u32 (.Constant 0#u32) 0#u32)) p.origin := by
      unfold instructionAt
      rw [pc]
      exact ⟨read_item _ _ _ rfl, read_item _ _ _ rfl⟩
    simp only [afterSteps, leftDebit, beginDebit, closed]
    exact run_of_eq (step_exhausted text s p m budget p.origin (toStr "[") atIndex .index rfl active exhausted)

private def leftSite (l : Expr) : Span × Str := (l.span, toStr "evaluate")
private def indexSite (root : Expr) : Span × Str := (root.span, toStr "[")

private theorem before_final (s : Evaluation) (steps : Usize) (earlier : List (Span × Str))
    (site : Span × Str) (out : Outcome Value) (spent : steps.val = earlier.length) :
    afterSteps s steps (earlier ++ [site]) out = rejectedStep s site.1 site.2 := by
  induction earlier generalizing steps with
  | nil =>
    obtain ⟨span, operation⟩ := site
    cases debit : steps.checked_sub 1#usize
    · simp only [List.nil_append, afterSteps, debit]
    · have paid := debit_value debit; simp at spent; omega
  | cons first tail ih =>
    obtain ⟨span, operation⟩ := first
    cases debit : steps.checked_sub 1#usize
    · have empty := debit_empty debit; simp at spent; omega
    · simp only [List.cons_append, afterSteps, debit]
      apply ih
      have remaining := debit_value debit
      simp only [List.length_cons] at spent
      omega

private theorem host_literal_admitted (lib : IndexOperand.Library) (text : PowerDiagnostics.Text)
    (ints : feelite.Feelite.IntegerProjectionPremises.Contracts) (itemsPop : ReceiverPop)
    (s : Evaluation) (steps : Usize) (root l r : Expr) (slot : Usize) (key : Key)
    (spelling : Str) (items : Collection Value) (right : OperandShape) (value : Value)
    (constant : right.constants = [value]) (fit : slot.val ≤ U32.max)
    (copy : RestatementView.Run (ValueCopyReturns value)
      (LinearIndexExtract.value.Value.Insts.CoreCloneClone.clone value) (· = value))
    (reads : match (generalizing := false) value with | .Number (.Wide _) => RestatementView.WideReads | _ => True)
    (copies : match (generalizing := false) IndexOperand.answer r (toStr "[") (IndexOperand.rows items).val value with
      | .Ok (.Number (.Wide _)) => RestatementView.WideCopyValue | _ => True)
    (active : EvaluationContext.is_cancelled s.context = .ok false)
    (named : readName key = .ok spelling) (found : Reads s.input slot (some (.List items))) (positive : 2 < steps.val) :
    let result := IndexOperand.answer r (toStr "[") (IndexOperand.rows items).val value
    RestatementView.Run (ValueCopyReturns value ∧ selectedReturns result)
      (evaluate.answer s (program root l r (.input slot key) right) steps) (· = (result, s)) := by
  let p := program root l r (.input slot key) right
  let result := IndexOperand.answer r (toStr "[") (IndexOperand.rows items).val value
  obtain ⟨m, budget, pc, base, width, stack, pointAt, room, run⟩ :=
    host_list_prefix lib.shared text s steps root l r slot key spelling items right fit active named found (by omega)
  change RestatementView.Run _ (evaluate.answer s p steps) _
  rw [run]
  obtain ⟨afterIndex, indexGuard, _⟩ := IndexRun.admitted s budget (by omega) active
  have indexAt : instructionAt p m (.Outlined (.Index 0#u32 (.Constant 0#u32) 0#u32)) p.origin := by
    unfold instructionAt
    rw [pc]
    cases right <;> simp only [OperandShape.constants, reduceCtorEq] at constant <;>
      exact ⟨read_item _ _ _ rfl, read_item _ _ _ rfl⟩
  let r0 := UScalar.cast .Usize 0#u32
  have resultOffset : (m.base + r0 : Result Usize) = .ok r0 := base ▸ zero_base 0#u32
  have resultRoom : r0.val < m.registers.val.length := by
    rw [width, show r0.val = (0#u32).val from U32.cast_Usize_val_eq _]
    scalar_tac
  let m3 := {m with pc := 3#u32, index_receivers := alloc.vec.Vec.new _}
  have entry : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Value)
      p.constants (UScalar.cast .Usize 0#u32) = .ok value := by
    apply read_item
    change (alloc.vec.Vec.from ((OperandShape.input slot key).constants ++ right.constants) _).val[(0#u32).val]? = _
    rw [alloc.vec.Vec.from_val, constant]
    rfl
  have resultRoom' : r0.val < m3.registers.val.length := by simpa [m3] using resultRoom
  have finish (v : Value) (_ : result = .Ok v) := write_and_finish p m3 4#u32 v
    resultOffset resultRoom' (by
      cases right <;> simp only [OperandShape.constants, reduceCtorEq] at constant <;>
        exact ⟨read_item _ _ _ rfl, read_item _ _ _ rfl⟩) rfl
  have advanced : (m.pc + 1#u32 : Result U32) = .ok 3#u32 := by rw [pc]; rfl
  have afterCopy (copied : LinearIndexExtract.value.Value.Insts.CoreCloneClone.clone value = .ok value) :
      RestatementView.Run (selectedReturns result) (run_next.answer s p m budget) (· = (result, s)) := by
    rw [selectedReturns_copy]
    exact IndexRun.selected_answer_run lib text ints s p m m3 budget afterIndex 0#u32 0#u32 3#u32
      (.Constant 0#u32) p.origin (listPoint l r right) r items (alloc.vec.Vec.new _) value (toStr "[")
      indexAt indexGuard advanced pointAt (stack ▸ itemsPop items)
      (IndexInstructions.read_literal _ _ _ _ entry copied) rfl rfl reads copies finish
  constructor
  · intro out ran
    obtain ⟨_, read⟩ := IndexRun.index_read_returned s p m budget afterIndex 0#u32 0#u32 3#u32
      (.Constant 0#u32) p.origin (listPoint l r right) items (alloc.vec.Vec.new _)
      indexAt indexGuard advanced pointAt (stack ▸ itemsPop items) ran
    have copied := IndexRun.constant_returned m3 p 0#u32 value entry read
    obtain ⟨v, hv⟩ := copy.2 copied
    rw [copy.1 v hv] at hv
    exact (afterCopy hv).1 out ran
  · rintro ⟨copied, selected⟩
    obtain ⟨v, hv⟩ := copy.2 copied
    rw [copy.1 v hv] at hv
    exact (afterCopy hv).2 selected


def selectorResult (r : Expr) (nameText : Str) (items : Collection Value) :
    Option Value → Outcome Value
  | none => .Err (.SemanticStop (missing r.span nameText))
  | some v => IndexOperand.answer r (toStr "[") (IndexOperand.rows items).val v

private theorem host_literal_run (lib : IndexOperand.Library) (text : PowerDiagnostics.Text)
    (ints : feelite.Feelite.IntegerProjectionPremises.Contracts) (itemsPop : ReceiverPop)
    (s : Evaluation) (steps : Usize) (root l r : Expr) (slot : Usize) (key : Key)
    (spelling : Str) (items : Collection Value) (right : OperandShape) (value : Value)
    (constant : right.constants = [value]) (fit : slot.val ≤ U32.max)
    (copy : Run (ValueCopyReturns value)
      (LinearIndexExtract.value.Value.Insts.CoreCloneClone.clone value) (· = value))
    (reads : match (generalizing := false) value with | .Number (.Wide _) => RestatementView.WideReads | _ => True)
    (copies : match (generalizing := false) IndexOperand.answer r (toStr "[") (IndexOperand.rows items).val value with
      | .Ok (.Number (.Wide _)) => RestatementView.WideCopyValue | _ => True)
    (active : EvaluationContext.is_cancelled s.context = .ok false)
    (named : readName key = .ok spelling) (found : Reads s.input slot (some (.List items))) :
    let result := IndexOperand.answer r (toStr "[") (IndexOperand.rows items).val value
    Run (ValueCopyReturns value ∧ selectedReturns result)
      (evaluate.answer s (program root l r (.input slot key) right) steps)
      (· = afterSteps s steps [leftSite l, indexSite root, indexSite root] result) := by
  by_cases early : steps.val < 2
  · exact short_refused lib.shared text s steps root l r slot key spelling (.List items) right fit active named found
      trivial (fun _ => trivial) _ [indexSite root] early
  cases first : steps.checked_sub 1#usize
  · have empty := debit_empty first; omega
  rename_i afterInput
  have firstVal := debit_value first
  cases second : afterInput.checked_sub 1#usize
  · have empty := debit_empty second; omega
  rename_i afterBegin
  have secondVal := debit_value second
  cases third : afterBegin.checked_sub 1#usize
  · have refused := selector_refused (P := ValueCopyReturns value ∧
      selectedReturns (IndexOperand.answer r (toStr "[") (IndexOperand.rows items).val value))
      lib.shared text s steps root l r slot key spelling items right fit active named found
      afterInput afterBegin first second third (IndexOperand.answer r (toStr "[") (IndexOperand.rows items).val value) []
    cases right <;> simp only [OperandShape.constants, reduceCtorEq] at constant <;>
      exact refused
  · have thirdVal := debit_value third
    dsimp only
    rw [enough_steps _ _ _ _ (by simp; omega)]
    exact host_literal_admitted lib text ints itemsPop s steps root l r slot key spelling items right value constant
      fit copy reads copies active named found (by omega)


private theorem host_host_admitted (lib : IndexOperand.Library) (text : PowerDiagnostics.Text)
    (ints : feelite.Feelite.IntegerProjectionPremises.Contracts) (itemsPop : ReceiverPop)
    (s : Evaluation) (steps : Usize) (root l r : Expr) (leftSlot rightSlot : Usize) (leftKey rightKey : Key)
    (leftName rightName : Str) (items : Collection Value) (selector : Option Value)
    (leftFit : leftSlot.val ≤ U32.max)
    (rightFit : rightSlot.val ≤ U32.max)
    (active : EvaluationContext.is_cancelled s.context = .ok false)
    (leftNamed : readName leftKey = .ok leftName) (leftFound : Reads s.input leftSlot (some (.List items)))
    (rightNamed : readName rightKey = .ok rightName) (rightRead : Reads s.input rightSlot selector)
    (content : ∀ v, selector = some v → ValueCopyContent v)
    (reads : ∀ v, selector = some v →
      match (generalizing := false) v with | .Number (.Wide _) => RestatementView.WideReads | _ => True)
    (copies : match (generalizing := false) selectorResult r rightName items selector with
      | .Ok (.Number (.Wide _)) => RestatementView.WideCopyValue | _ => True) (positive : 2 < steps.val) :
    RestatementView.Run
      (selector.elim True ValueCopyReturns ∧ selectedReturns (selectorResult r rightName items selector))
      (evaluate.answer s (program root l r (.input leftSlot leftKey) (.input rightSlot rightKey)) steps)
      (· = afterSteps s steps ([leftSite l, indexSite root, leftSite r] ++
        (if selector.isSome then [indexSite root] else [])) (selectorResult r rightName items selector)) := by
  let right := OperandShape.input rightSlot rightKey
  let p := program root l r (.input leftSlot leftKey) right
  obtain ⟨m, budget, pc, base, width, stack, pointAt, room, run⟩ :=
    host_list_prefix lib.shared text s steps root l r leftSlot leftKey leftName items right leftFit active
      leftNamed leftFound (by omega)
  change RestatementView.Run _ (evaluate.answer s p steps) _
  rw [run]
  obtain ⟨afterInput, inputGuard, inputDebit⟩ := IndexRun.admitted s budget (by omega) active
  have atInput : instructionAt p m (.Input 2#u32 (UScalar.cast .U32 rightSlot) 1#u32)
      ⟨r.span, .Static (toStr "evaluate")⟩ := by
    unfold instructionAt
    rw [pc]
    exact ⟨read_item _ _ _ rfl, read_item _ _ _ rfl⟩
  have rightAt : (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Key) p.names
      (UScalar.cast .Usize 1#u32) >>= readName) = .ok rightName := by
    have atName : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Key) p.names
        (UScalar.cast .Usize 1#u32) = .ok rightKey := read_item _ _ _ rfl
    simp only [atName, bind_tc_ok, rightNamed]
  have next : (m.pc + 1#u32 : Result U32) = .ok 3#u32 := by rw [pc]; rfl
  have lookup := slot_round_trip rightSlot rightFit ▸ rightRead
  cases selector with
  | none =>
    rw [enough_steps _ _ _ _ (by simp; omega)]
    exact run_of_eq (IndexRun.host_missing text s p m budget afterInput _ 2#u32 _ 1#u32 3#u32
      rightName atInput inputGuard next rightAt lookup)
  | some v =>
    let ix := UScalar.cast .Usize 2#u32
    have offset : (m.base + ix : Result Usize) = .ok ix := base ▸ zero_base 2#u32
    have valid : ix.val < m.registers.val.length := by
      rw [width, show ix.val = (2#u32).val from U32.cast_Usize_val_eq _]
      scalar_tac
    let stored := {m with pc := 3#u32, registers := m.registers.set ix v}
    have written : Machine.write {m with pc := 3#u32} 2#u32 v = .ok stored :=
      IndexInstructions.write_temporary _ _ _ _ offset (by simpa using valid)
    have afterCopy (returns : ValueCopyReturns v) :=
      IndexRun.host_then lib.shared text s p m stored budget afterInput _ 2#u32 _ 1#u32 3#u32
        rightName v atInput inputGuard next rightAt lookup returns (content v rfl) written
    have atIndex : instructionAt p stored (.Outlined (.Index 0#u32 (.Temp 2#u32) 0#u32)) p.origin :=
      ⟨read_item _ _ _ rfl, read_item _ _ _ rfl⟩
    let popped := {stored with pc := 4#u32, index_receivers := alloc.vec.Vec.new _}
    let read := {popped with registers := popped.registers.set ix .Null}
    have readSelector : Machine.read popped p (.Temp 2#u32) = .ok (v, read) := by
      have inBounds : ix.val < popped.registers.val.length := by simpa [popped, stored] using valid
      have taken := IndexInstructions.take_temporary popped 2#u32 ix offset inBounds
      have same : popped.registers.val[ix.val] = v :=
        alloc.vec.Vec.getElem_set_eq _ m.registers ix v (by simpa using valid)
      rw [same] at taken
      simpa only [Machine.read] using taken
    have resultOffset : (read.base + UScalar.cast .Usize 0#u32 : Result Usize) =
        .ok (UScalar.cast .Usize 0#u32) := base ▸ zero_base 0#u32
    have resultRoom : (UScalar.cast .Usize 0#u32).val < read.registers.val.length := by
      simpa [read, popped, stored] using (show (0 : Nat) < m.registers.val.length by omega)
    by_cases remains : 0 < afterInput.remaining.val
    · rw [enough_steps _ _ _ _ (by simp; omega)]
      obtain ⟨afterIndex, indexGuard, _⟩ := IndexRun.admitted s afterInput remains active
      have selected : RestatementView.Run (selectedReturns (selectorResult r rightName items (some v)))
          (run_next.answer s p stored afterInput) (· = (selectorResult r rightName items (some v), s)) := by
        rw [selectedReturns_copy]
        exact IndexRun.selected_answer_run lib text ints s p stored read afterInput afterIndex 0#u32 0#u32 4#u32
          (.Temp 2#u32) p.origin (listPoint l r right) r items (alloc.vec.Vec.new _) v (toStr "[")
          atIndex indexGuard rfl pointAt (stack ▸ itemsPop items) readSelector rfl rfl (reads v rfl) copies
          (fun value _ => write_and_finish p read 5#u32 value resultOffset resultRoom
            ⟨read_item _ _ _ rfl, read_item _ _ _ rfl⟩ rfl)
      constructor
      · intro out ran
        have returned := IndexRun.host_returned s p m budget afterInput _ 2#u32 _ 1#u32 3#u32
          rightName v atInput inputGuard next rightAt lookup ran
        exact selected.1 out ((afterCopy returned).symm.trans ran)
      · rintro ⟨returned, outcome⟩
        rw [afterCopy returned]
        exact selected.2 outcome
    · have stopped := step_exhausted text s p stored afterInput p.origin (toStr "[") atIndex .index rfl active (by omega)
      rw [show (if (some v : Option Value).isSome then [indexSite root] else []) = [indexSite root] by rfl,
        before_final s steps [leftSite l, indexSite root, leftSite r] (indexSite root) _ (by simp; omega)]
      have finished (ready : ValueCopyReturns v) := (afterCopy ready).trans stopped
      refine ⟨?_, fun ready => ⟨_, finished ready.1⟩⟩
      intro out ran
      have returned := IndexRun.host_returned s p m budget afterInput _ 2#u32 _ 1#u32 3#u32
        rightName v atInput inputGuard next rightAt lookup ran
      exact Result.ok_injective (ran.symm.trans (finished returned))

theorem host_host (lib : IndexOperand.Library) (text : PowerDiagnostics.Text)
    (ints : feelite.Feelite.IntegerProjectionPremises.Contracts) (itemsPop : ReceiverPop)
    (s : Evaluation) (steps : Usize) (root l r : Expr) (leftSlot rightSlot : Usize) (leftKey rightKey : Key)
    (leftName rightName : Str) (items : Collection Value) (selector : Option Value)
    (leftFit : leftSlot.val ≤ U32.max)
    (rightFit : rightSlot.val ≤ U32.max)
    (active : EvaluationContext.is_cancelled s.context = .ok false)
    (leftNamed : readName leftKey = .ok leftName) (leftFound : Reads s.input leftSlot (some (.List items)))
    (rightNamed : readName rightKey = .ok rightName) (rightRead : Reads s.input rightSlot selector)
    (content : ∀ v, selector = some v → ValueCopyContent v)
    (reads : ∀ v, selector = some v →
      match (generalizing := false) v with | .Number (.Wide _) => RestatementView.WideReads | _ => True)
    (copies : match (generalizing := false) selectorResult r rightName items selector with
      | .Ok (.Number (.Wide _)) => RestatementView.WideCopyValue | _ => True) :
    Run (selector.elim True ValueCopyReturns ∧ selectedReturns (selectorResult r rightName items selector))
      (evaluate.answer s (program root l r (.input leftSlot leftKey) (.input rightSlot rightKey)) steps)
      (· = afterSteps s steps ([leftSite l, indexSite root, leftSite r] ++
        (if selector.isSome then [indexSite root] else [])) (selectorResult r rightName items selector)) := by
  let tail := if selector.isSome then [indexSite root] else []
  by_cases early : steps.val < 2
  · exact short_refused lib.shared text s steps root l r leftSlot leftKey leftName (.List items) (.input rightSlot rightKey)
      leftFit active leftNamed leftFound trivial (fun _ => trivial) _ (leftSite r :: tail) early
  cases first : steps.checked_sub 1#usize
  · have empty := debit_empty first; omega
  rename_i afterInput
  have firstVal := debit_value first
  cases second : afterInput.checked_sub 1#usize
  · have empty := debit_empty second; omega
  rename_i afterBegin
  have secondVal := debit_value second
  cases third : afterBegin.checked_sub 1#usize
  · exact selector_refused lib.shared text s steps root l r leftSlot leftKey leftName items (.input rightSlot rightKey)
      leftFit active leftNamed leftFound afterInput afterBegin first second third _ tail
  · have thirdVal := debit_value third
    exact host_host_admitted lib text ints itemsPop s steps root l r leftSlot rightSlot leftKey rightKey
      leftName rightName items selector leftFit rightFit active leftNamed leftFound rightNamed rightRead content
      reads copies (by omega)


theorem literal_rejected (text : PowerDiagnostics.Text) (s : Evaluation) (steps : Usize) (root l r : Expr)
    (left right : OperandShape) (receiver : Value)
    (copy : RestatementView.Run (ValueCopyReturns receiver)
      (LinearIndexExtract.value.Value.Insts.CoreCloneClone.clone receiver) (· = receiver))
    (literal : left.constants = [receiver]) (nonNull : receiver ≠ .Null) (nonList : ∀ xs, receiver ≠ .List xs)
    (active : EvaluationContext.is_cancelled s.context = .ok false) :
    RestatementView.Run (ValueCopyReturns receiver) (evaluate.answer s (program root l r left right) steps)
      (fun actual => IndexLiteralRun.visit steps s root.span (toStr "[") (fun _ =>
        .ok (.Err (IndexOperand.reject l.span (toStr "[") (toStr "filtering requires a list receiver")), s)) =
        .ok actual) := by
  let p := program root l r left right
  let point : SelectionSite := ⟨l.span, r.span,
    if right.names.isEmpty then 2#u32 else 3#u32⟩
  obtain ⟨m, made, pc, _, _, _, _⟩ := IndexRun.initial_machine p
  have atBegin : instructionAt p m (.Outlined (.BeginIndex 0#u32 (.Constant 0#u32) 0#u32)) p.origin := by
    unfold instructionAt
    rw [pc]
    cases left <;> simp only [OperandShape.constants, reduceCtorEq] at literal <;>
      cases right <;> exact ⟨first_item .., first_item ..⟩
  have atPoint : selectionAt p 0#u32 point := by
    cases left <;> simp only [OperandShape.constants, reduceCtorEq] at literal <;> cases right <;>
      apply read_item <;>
      simp only [p, program, point, alloc.vec.Vec.from_val, List.getElem?_cons_zero,
        show (0#u32).val = 0 by scalar_tac, Option.some.injEq, SelectionSite.mk.injEq,
        true_and, OperandShape.names, List.isEmpty_nil, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] <;>
      apply UScalar.eq_of_val_eq <;>
      rw [UScalar.cast_val_mod_pow_of_inBounds_eq] <;> simp [IndexLowering.code]
  have entry : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Value)
      p.constants (UScalar.cast .Usize 0#u32) = .ok receiver := by
    apply read_item
    change (alloc.vec.Vec.from (left.constants ++ right.constants) _).val[(0#u32).val]? = _
    rw [alloc.vec.Vec.from_val, literal]
    rfl
  have next : (m.pc + 1#u32 : Result U32) = .ok 1#u32 := by rw [pc]; rfl
  change RestatementView.Run _ (evaluate.answer s p steps) _
  simp only [evaluate.answer_start, made, IndexRun.initial_budget, Std.bind_ok]
  cases charged : Usize.checked_sub steps 1#usize
  · have stopped := visit_run text s p m steps p.origin (toStr "[") atBegin .beginIndex rfl active
      (fun _ => run_next.answer s p m (IndexRun.initialBudget steps)) (fun _ _ => rfl)
    simp only [IndexLiteralRun.visit, charged] at stopped ⊢
    rw [stopped]
    exact ⟨fun _ eq => by simpa [p, program] using eq, fun _ => ⟨_, rfl⟩⟩
  rename_i leftSteps
  let budget : LinearIndexExtract.eval.state.StepBudget := ⟨leftSteps⟩
  have admitted := IndexRun.initial_guard s steps leftSteps active charged
  simp only [IndexLiteralRun.visit, charged]
  have afterCopy (returns : ValueCopyReturns receiver) :
      run_next.answer s p m (IndexRun.initialBudget steps) = .ok
        (.Err (IndexOperand.reject l.span (toStr "[") (toStr "filtering requires a list receiver")), s) := by
    obtain ⟨v, hv⟩ := copy.2 returns
    rw [copy.1 v hv] at hv
    exact IndexRun.receiver_rejected text s p m _ (IndexRun.initialBudget steps) budget 0#u32 0#u32 1#u32
      (.Constant 0#u32) p.origin point receiver (toStr "[") atBegin admitted next atPoint
      (IndexInstructions.read_literal _ _ _ _ entry hv) rfl nonNull nonList
  constructor
  · intro out ran
    have actual := ran
    unfold selectionAt at atPoint
    rw [run_next.answer_next, IndexInstructions.step_beginIndex s p m (IndexRun.initialBudget steps)
      p.origin 0#u32 0#u32 (.Constant 0#u32) atBegin] at ran
    simp only [IndexInstructions.afterOutlined, admitted, next, Std.bind_ok,
      LinearIndexExtract.eval.source_eval.step_outlined, lift, atPoint, Std.bind_assoc,
      Std.uncurry_apply_pair] at ran
    obtain ⟨_, read, _⟩ := NumberStorageProof.bind_returned ran
    exact (afterCopy (IndexRun.constant_returned {m with pc := 1#u32} p 0#u32 receiver entry read)).symm.trans actual
  · intro returns
    exact ⟨_, afterCopy returns⟩

private theorem host_short_admitted (shared : SharedCopy) (text : PowerDiagnostics.Text) (s : Evaluation) (steps : Usize) (root l r : Expr)
    (slot : Usize) (key : Key) (spelling : Str) (receiver : Value) (right : OperandShape)
    (fit : slot.val ≤ U32.max) (active : EvaluationContext.is_cancelled s.context = .ok false)
    (named : readName key = .ok spelling) (found : Reads s.input slot (some receiver))
    (nonList : ∀ xs, receiver ≠ .List xs)
    (content : ValueCopyContent receiver) (positive : 1 < steps.val) :
    RestatementView.Run (ValueCopyReturns receiver) (evaluate.answer s (program root l r (.input slot key) right) steps)
      (· = ((match (generalizing := false) receiver with
        | .Null => .Ok .Null
        | _ => .Err (IndexOperand.reject l.span (toStr "[") (toStr "filtering requires a list receiver"))), s)) := by
  let p := program root l r (.input slot key) right
  let point := listPoint l r right
  obtain ⟨m, read, budget, pc, _, base, width, _, load, room, returned, run⟩ :=
    host_value_prefix shared text s steps root l r slot key spelling receiver right fit active named found content (by omega)
  change RestatementView.Run _ (evaluate.answer s p steps) _
  have afterCopy (returns : ValueCopyReturns receiver) :
      evaluate.answer s p steps = .ok ((match (generalizing := false) receiver with
        | .Null => .Ok .Null
        | _ => .Err (IndexOperand.reject l.span (toStr "[") (toStr "filtering requires a list receiver"))), s) := by
    rw [run returns]
    obtain ⟨left, guard, _⟩ := IndexRun.admitted s budget (by omega) active
    have atBegin : instructionAt p m (.Outlined (.BeginIndex 0#u32 (.Temp 1#u32) 0#u32)) p.origin := by
      unfold instructionAt
      rw [pc]
      cases right <;> exact ⟨read_item _ _ _ rfl, read_item _ _ _ rfl⟩
    have next : (m.pc + 1#u32 : Result U32) = .ok 2#u32 := by rw [pc]; rfl
    have atPoint := host_point root l r slot key right
    cases receiver with
    | Null =>
      let written := {read with registers := read.registers.set (UScalar.cast .Usize 0#u32) .Null}
      have offset : (read.base + UScalar.cast .Usize 0#u32 : Result Usize) =
          .ok (UScalar.cast .Usize 0#u32) := base ▸ zero_base 0#u32
      have room : (UScalar.cast .Usize 0#u32).val < read.registers.val.length := by rw [width]; scalar_tac
      have saved : Machine.write read 0#u32 .Null = .ok written :=
        IndexInstructions.write_temporary _ _ _ _ offset room
      have finished : IndexRun.Finishes p {written with pc := point.done} 0#u32 .Null := by
        let nextPc := if right.names.isEmpty then 4#u32 else 5#u32
        let cleared := {written with pc := nextPc, registers := written.registers.set (UScalar.cast .Usize 0#u32) .Null}
        refine ⟨p.origin, nextPc, cleared, ?_, ?_, ?_⟩
        · cases right <;> exact ⟨read_item _ _ _ rfl, read_item _ _ _ rfl⟩
        · cases right <;> rfl
        · have valid : (UScalar.cast .Usize 0#u32).val < written.registers.val.length := by simpa [written] using room
          have taken := IndexInstructions.take_temporary {written with pc := nextPc} 0#u32 _ offset valid
          have savedValue : written.registers.val[(UScalar.cast .Usize 0#u32).val] = .Null :=
            alloc.vec.Vec.getElem_set_eq _ read.registers _ _ valid
          rwa [savedValue] at taken
      exact IndexRun.null_receiver s p m read written budget left 0#u32 0#u32 2#u32 (.Temp 1#u32)
        p.origin point atBegin guard next atPoint load rfl saved finished
    | List xs => exact False.elim (nonList xs rfl)
    | _ =>
      exact IndexRun.receiver_rejected text s p m read budget left 0#u32 0#u32 2#u32 (.Temp 1#u32)
        p.origin point _ (toStr "[") atBegin guard next atPoint load rfl (by intro h; contradiction) nonList
  exact ⟨fun r ran => Result.ok_injective (ran.symm.trans (afterCopy (returned r ran))),
    fun ready => ⟨_, afterCopy ready⟩⟩

structure Form (root : ParsedTree) where
  receiver : Expr
  selector : Expr
  kind : IndexShape root receiver selector

abbrev Form.query {root : ParsedTree} (f : Form root) : Expr := f.kind.query

theorem host_short (shared : SharedCopy) (text : PowerDiagnostics.Text) (s : Evaluation) (steps : Usize) (root l r : Expr)
    (slot : Usize) (key : Key) (spelling : Str) (receiver : Value) (right : OperandShape)
    (fit : slot.val ≤ U32.max) (active : EvaluationContext.is_cancelled s.context = .ok false)
    (named : readName key = .ok spelling) (found : Reads s.input slot (some receiver))
    (nonList : ∀ xs, receiver ≠ .List xs) (content : ValueCopyContent receiver) :
    Run (ValueCopyReturns receiver) (evaluate.answer s (program root l r (.input slot key) right) steps)
      (· = afterSteps s steps [leftSite l, indexSite root] (match (generalizing := false) receiver with
        | .Null => .Ok .Null
        | _ => .Err (IndexOperand.reject l.span (toStr "[") (toStr "filtering requires a list receiver")))) := by
  by_cases early : steps.val < 2
  · exact short_refused shared text s steps root l r slot key spelling receiver right fit active named found
      content id _ [] early
  · rw [enough_steps _ _ _ _ (by simp; omega)]
    exact host_short_admitted shared text s steps root l r slot key spelling receiver right fit active named found
      nonList content (by omega)


def Form.result {root : ParsedTree} (f : Form root) (selector : Outcome Value) :
    Outcome Value → Outcome Value
  | .Err e => .Err e
  | .Ok .Null => .Ok .Null
  | .Ok (.List items) =>
    match selector with
    | .Err failure => .Err failure
    | .Ok v => IndexOperand.answer f.query (toStr "[") (IndexOperand.rows items).val v
  | .Ok _ => .Err (IndexOperand.reject f.receiver.span (toStr "[") (toStr "filtering requires a list receiver"))

abbrev FitsHostSlot (e : Expr) : Prop :=
  ∀ slot key, e.kind = .Host slot key → slot.val ≤ U32.max

open RestatementView (IsNarrow WideCopyValue WideReads Run)

def Form.steps {root : ParsedTree} (f : Form root) (lhs rhs : Outcome Value) : List (Span × Str) :=
  match f.receiver.kind with
  | .Host .. =>
    leftSite f.receiver :: (match lhs with
      | .Err _ => []
      | .Ok (.List _) =>
        indexSite root.root :: (match f.query.kind with
          | .Host .. => leftSite f.query :: (match rhs with
            | .Err _ => []
            | .Ok _ => [indexSite root.root])
          | _ => [indexSite root.root])
      | .Ok _ => [indexSite root.root])
  | _ => [indexSite root.root]

private theorem one_step (s : Evaluation) (steps : Usize) (span : Span) (operation : Str)
    (out : Outcome Value) :
    IndexLiteralRun.visit steps s span operation (fun _ => .ok (out, s)) =
      .ok (afterSteps s steps [(span, operation)] out) := by
  cases checked : steps.checked_sub 1#usize <;> simp only [IndexLiteralRun.visit, afterSteps, rejectedStep, checked]

private theorem one_step_run {P : Prop} {raw : IndexLiteralRun.Answer}
    {s : Evaluation} {steps : Usize} {span : Span} {operation : Str} {out : Outcome Value}
    (ran : Run P raw (fun result =>
      IndexLiteralRun.visit steps s span operation (fun _ => .ok (out, s)) = .ok result)) :
    Run P raw (· = afterSteps s steps [(span, operation)] out) :=
  ⟨fun v actual => Result.ok_injective ((ran.1 v actual).symm.trans (one_step _ _ _ _ _)), ran.2⟩

def OperandReturns (p : LinearProgram) (slot : Nat) (e : Expr) (result : Outcome Value) : Prop :=
  match e.kind with
  | .Host .. => selectedReturns result
  | .Number _ => ExactStack.constantReturns p.constants.val slot
  | _ => True

def ExecutionReturns (p : LinearProgram) {root : ParsedTree} (f : Form root)
    (lhs rhs : Outcome Value) : Prop :=
  OperandReturns p 0 f.receiver lhs ∧
  (∀ items, lhs = .Ok (.List items) →
    let slot := match f.receiver.kind with | .Host .. => 0 | _ => 1
    OperandReturns p slot f.query rhs ∧ selectedReturns (f.result rhs lhs))

def CopyOutcome : Outcome Value → Prop
  | .Ok (.Number n) => IsNarrow n ∨ WideCopyValue
  | _ => True

def ReadOutcome : Outcome Value → Prop
  | .Ok (.Number n) => IsNarrow n ∨ WideReads
  | _ => True

def SelectionContent {root : ParsedTree} (f : Form root) (lhs rhs : Outcome Value) : Prop :=
  CopyOutcome lhs ∧
  (∀ items, lhs = .Ok (.List items) →
    CopyOutcome rhs ∧ ReadOutcome rhs ∧ CopyOutcome (f.result rhs lhs))

def Checks.selected_program : Prop :=
  ∀ (_lib : IndexOperand.Library) (_text : PowerDiagnostics.Text)
    (_calls : IntegerBoundary.Calls) (_pop : SelectorScopePop) (_itemsPop : ReceiverPop)
    (s : Evaluation) (steps : Usize) (root : ParsedTree) (f : Form root)
    (right : OperandShape) (_rightKind : f.query.kind = right.kind)
    (lhs rhs : Outcome Value) (_receiver : OrderingEvaluation.Leaf s.input f.receiver lhs)
    (_selector : ∀ items, lhs = .Ok (.List items) → OrderingEvaluation.Leaf s.input f.query rhs)
    (_receiverFits : FitsHostSlot f.receiver) (_selectorFits : FitsHostSlot f.query)
    (_active : EvaluationContext.is_cancelled s.context = .ok false),
    SelectionContent f lhs rhs →
    let lowerReturns := fun e : Expr => match e.kind with
      | .Number n => RestatementView.NumberCloneReturns n
      | _ => True
    RestatementView.Run (lowerReturns f.receiver ∧ lowerReturns f.query ∧
      (∀ p, LinearProgram.lower root = .ok p → ExecutionReturns p f lhs rhs))
      (do let p ← LinearProgram.lower root; evaluate.answer s p steps) (· = afterSteps s steps (f.steps lhs rhs) (f.result rhs lhs))

private theorem copyContent (v : Value) (content : CopyOutcome (.Ok v)) : ValueCopyContent v := by
  cases v with
  | Number n =>
    cases n with
    | Narrow _ => trivial
    | Wide _ => exact content.resolve_left id
  | _ => trivial

private theorem readContent (v : Value) (content : ReadOutcome (.Ok v)) :
    match (generalizing := false) v with | .Number (.Wide _) => WideReads | _ => True := by
  cases v with
  | Number n =>
    cases n with
    | Narrow _ => trivial
    | Wide _ => exact content.resolve_left id
  | _ => trivial

private theorem resultContent (r : Outcome Value) (content : CopyOutcome r) :
    match (generalizing := false) r with | .Ok (.Number (.Wide _)) => WideCopyValue | _ => True := by
  cases r with
  | Err _ => trivial
  | Ok v =>
    cases v with
    | Number n => cases n with | Narrow _ => trivial | Wide _ => exact content.resolve_left id
    | _ => trivial

private theorem shapeKind_injective {x y : OperandShape} (same : x.kind = y.kind) : x = y := by
  cases x <;> cases y <;> simp_all [OperandShape.kind]

private theorem numberSlotReturn (p : LinearProgram) (slot : Nat) (n : Number)
    (entry : p.constants.val[slot]? = some (.Number n))
    (returns : ExactStack.constantReturns p.constants.val slot) : ValueCopyReturns (.Number n) := by
  cases n with
  | Narrow _ => trivial
  | Wide ptr => exact returns ptr entry

theorem loweredOperandReturns (shape copied : OperandShape)
    (run : IndexLowering.copyShape shape = .ok copied) :
    match shape.kind with
    | .Number n => RestatementView.NumberCloneReturns n
    | _ => True := by
  cases shape with
  | number n =>
    change Std.bind (LinearIndexExtract.number.Number.Insts.CoreCloneClone.clone n)
      (fun value => .ok (.number value)) = .ok copied at run
    obtain ⟨v, clone, _⟩ := NumberStorageProof.bind_returned run
    have actual : OrderingEvaluation.cloneValue (.Number n) = .ok (.Number v) := by
      rw [OrderingEvaluation.numeric_copy_call]
      change Std.bind (LinearIndexExtract.number.Number.Insts.CoreCloneClone.clone n) _ = _
      rw [clone, Std.bind_ok]
    cases n <;> exact IndexRun.copy_returned _ actual
  | _ => trivial

private theorem selectedLowering (lib : IndexOperand.Library) (pop : SelectorScopePop)
    (s : Evaluation) (steps : Usize) (root : ParsedTree) (f : Form root) (left right : OperandShape)
    (leftKind : f.receiver.kind = left.kind) (rightKind : f.query.kind = right.kind)
    (lhs rhs : Outcome Value)
    (leftContent : ∀ p, left.kind = .Number (.Wide p) → WideCopyValue)
    (execute : ∀ r, IndexLowering.copyShape right = .ok r →
      let p := program root.root f.receiver f.query left r
      Run (ExecutionReturns p f lhs rhs) (evaluate.answer s p steps) (· = afterSteps s steps (f.steps lhs rhs) (f.result rhs lhs))) :
    let lowerReturns := fun e : Expr => match e.kind with
      | .Number n => RestatementView.NumberCloneReturns n
      | _ => True
    Run (lowerReturns f.receiver ∧ lowerReturns f.query ∧
      (∀ p, LinearProgram.lower root = .ok p → ExecutionReturns p f lhs rhs))
      (do let p ← LinearProgram.lower root; evaluate.answer s p steps) (· = afterSteps s steps (f.steps lhs rhs) (f.result rhs lhs)) := by
  have shape := IndexLowering.lowering_effect lib.shared pop root f.receiver f.selector left right
    f.kind leftKind rightKind
  have copied := IndexLowering.shapeRun left leftContent
  constructor
  · intro result ran
    obtain ⟨p, compiled, ran⟩ := NumberStorageProof.bind_returned ran
    rw [shape] at compiled
    obtain ⟨l, hl, rest⟩ := NumberStorageProof.bind_returned compiled
    obtain ⟨r, hr, built⟩ := NumberStorageProof.bind_returned rest
    have hl' := copied.1 l hl
    subst l
    have path := (Result.ok_injective built).symm
    exact (execute r hr).1 result (path ▸ ran)
  · rintro ⟨leftReturns, rightReturns, execution⟩
    rw [leftKind] at leftReturns
    rw [rightKind] at rightReturns
    have first : match left.kind with | .Number (.Wide p) => RestatementView.CloneReturns p | _ => True := by
      cases left with
      | number n => cases n <;> exact leftReturns
      | _ => trivial
    have second : match right.kind with | .Number (.Wide p) => RestatementView.CloneReturns p | _ => True := by
      cases right with
      | number n => cases n <;> exact rightReturns
      | _ => trivial
    obtain ⟨l, hl⟩ := copied.2 first
    have hl' := copied.1 l hl
    subst l
    obtain ⟨r, hr⟩ := IndexLowering.shapeReturns right second
    have lowered : LinearProgram.lower root = .ok (program root.root f.receiver f.query left r) := by
      rw [shape, hl, Std.bind_ok, hr, Std.bind_ok]
      rfl
    obtain ⟨out, ran⟩ := (execute r hr).2 (execution _ lowered)
    refine ⟨out, ?_⟩
    rw [lowered]
    rw [Std.bind_ok]
    exact ran

theorem selected_program : Checks.selected_program := by
  intro lib text calls pop itemsPop s steps root f right rightKind lhs rhs receiver selector receiverFits
    selectorFits active ready
  have ints := IntegerBoundary.contracts calls
  cases receiver with
  | number n kind =>
    apply selectedLowering lib pop s steps root f (.number n) right kind rightKind _ _
    · intro p wide
      have same := OutcomeCall.«syntax».ast.ExprKind.Number.inj wide
      subst n
      exact ready.1.resolve_left id
    · intro r _
      simp only [Form.steps, kind, Form.result, indexSite]
      apply run_returns (one_step_run (literal_rejected text s steps root.root f.receiver f.query (.number n) r (.Number n)
        (show Run _ (OrderingEvaluation.cloneValue (.Number n)) _ from
          OrderingEvaluation.number_copy_run n (copyContent (.Number n) ready.1))
        rfl (by intro h; cases h) (by intro xs h; cases h) active))
      intro h
      have returns := h.1
      simp only [OperandReturns, kind] at returns
      exact numberSlotReturn _ 0 n (by rfl) returns
  | boolean b kind =>
    apply selectedLowering lib pop s steps root f (.boolean b) right kind rightKind _ _
    · intro p wide; cases wide
    · intro r _
      simp only [Form.steps, kind, Form.result, indexSite]
      exact run_returns (one_step_run (literal_rejected text s steps root.root f.receiver f.query (.boolean b) r (.Boolean b)
        (show Run _ (OrderingEvaluation.cloneValue (.Boolean b)) _ from
          OrderingEvaluation.value_copy lib.shared (.Boolean b) trivial)
        rfl (by intro h; cases h) (by intro xs h; cases h) active)) (fun _ => trivial)
  | null kind =>
    apply selectedLowering lib pop s steps root f .null right kind rightKind _ _
    · intro p wide; cases wide
    · intro r _
      simp only [Form.steps, kind, Form.result, indexSite]
      exact run_of_eq ((null_receiver text s steps root.root f.receiver f.query r active).trans (one_step _ _ _ _ _))
  | host slot key spelling v kind named bound =>
    apply selectedLowering lib pop s steps root f (.input slot key) right kind rightKind _ _
    · intro p wide; cases wide
    · intro r copied
      have fit := receiverFits slot key kind
      cases v with
      | none =>
        simp only [Form.steps, kind, Form.result, OrderingEvaluation.lookupResult, leftSite]
        exact run_of_eq ((receiver_missing text s steps root.root f.receiver f.query slot key spelling r
          fit active named bound).trans (one_step _ _ _ _ _))
      | some value =>
        cases value with
        | List items =>
          obtain ⟨copy, reads, result⟩ := ready.2 items rfl
          have leaf := selector items rfl
          have hostContent : ∀ v, rhs = .Ok v → ValueCopyContent v := by
            intro v h
            exact copyContent v (h ▸ copy)
          have selectReads : ∀ v, rhs = .Ok v → (match v with
              | .Number (.Wide _) => WideReads | _ => True) := by
            intro v h
            exact readContent v (h ▸ reads)
          have selectCopy := resultContent _ result
          have literal (shape : OperandShape) (value : Value) (constants : shape.constants = [value])
              (hq : f.query.kind = shape.kind) (answer : rhs = .Ok value) :
              Run (ExecutionReturns (program root.root f.receiver f.query (.input slot key) r) f
                (.Ok (.List items)) rhs) (evaluate.answer s (program root.root f.receiver f.query (.input slot key) r) steps)
                (· = afterSteps s steps (f.steps (.Ok (.List items)) rhs) (f.result rhs (.Ok (.List items)))) := by
            have eq := shapeKind_injective (rightKind.symm.trans hq)
            subst right
            have same := (IndexLowering.shapeRun shape (by
              intro ptr num
              cases shape <;> simp only [OperandShape.kind, reduceCtorEq] at num
              next n =>
                cases num
                simp only [OperandShape.constants, List.cons.injEq] at constants
                rw [← constants.1] at answer
                exact hostContent _ answer)).1 r copied
            subst r
            subst rhs
            have trail : f.steps (.Ok (.List items)) (.Ok value) = [leftSite f.receiver, indexSite root.root, indexSite root.root] := by
              cases shape <;> simp [OperandShape.constants] at constants <;> simp [Form.steps, kind, hq, OperandShape.kind]
            rw [trail]
            apply run_returns (host_literal_run lib text ints itemsPop s steps root.root f.receiver f.query slot key spelling
              items shape value constants fit
              (show Run _ (OrderingEvaluation.cloneValue value) _ from
                OrderingEvaluation.value_copy lib.shared value (hostContent _ rfl))
              (selectReads _ rfl) selectCopy active named bound)
            intro h
            obtain ⟨operand, selected⟩ := h.2 items rfl
            refine ⟨?_, selected⟩
            cases shape <;> simp only [OperandShape.kind, OperandShape.constants, reduceCtorEq] at constants hq
            next n =>
              have eq : Value.Number n = value := (List.cons.inj constants).1
              subst value
              simp only [OperandReturns, hq, kind] at operand
              exact numberSlotReturn _ 0 n (by rfl) operand
            all_goals cases constants; trivial
          cases leaf with
          | number n kind => exact literal (.number n) (.Number n) rfl kind rfl
          | boolean b kind => exact literal (.boolean b) (.Boolean b) rfl kind rfl
          | null kind => exact literal .null .Null rfl kind rfl
          | host j k label found queryKind queryNamed queryRead =>
            have eq : right = .input j k := shapeKind_injective (rightKind.symm.trans queryKind)
            subst right
            have eqR : r = .input j k := (Result.ok_injective copied).symm
            subst r
            have resultEq : f.result (OrderingEvaluation.lookupResult f.query.span label found)
                (OrderingEvaluation.lookupResult f.receiver.span spelling (some (.List items))) =
                selectorResult f.query label items found := by
              cases found <;> rfl
            rw [resultEq] at selectCopy ⊢
            have trail : f.steps (OrderingEvaluation.lookupResult f.receiver.span spelling (some (.List items)))
                (OrderingEvaluation.lookupResult f.query.span label found) =
                [leftSite f.receiver, indexSite root.root, leftSite f.query] ++
                  (if found.isSome then [indexSite root.root] else []) := by
              cases found <;> simp [Form.steps, kind, queryKind, OrderingEvaluation.lookupResult]
            rw [trail]
            apply run_returns (host_host lib text ints itemsPop s steps root.root f.receiver f.query slot j key k
              spelling label items found fit (selectorFits j k queryKind) active named bound queryNamed queryRead
              (by intro v hv; cases hv; exact hostContent v rfl)
              (by intro v hv; cases hv; exact selectReads v rfl) selectCopy)
            intro h
            obtain ⟨operand, selected⟩ := h.2 items rfl
            refine ⟨?_, resultEq ▸ selected⟩
            cases found with
            | none => trivial
            | some v =>
              simp only [OperandReturns, queryKind, OrderingEvaluation.lookupResult] at operand
              exact Eq.mp (selectedReturns_copy (.Ok v)) operand
        | _ =>
          simp only [Form.steps, kind, Form.result, OrderingEvaluation.lookupResult]
          apply run_returns (host_short lib.shared text s steps root.root f.receiver f.query slot key spelling _ r
            fit active named bound (by intro xs h; cases h) (copyContent _ ready.1))
          intro h
          simp only [ExecutionReturns, OperandReturns, kind] at h
          exact Eq.mp (selectedReturns_copy (.Ok _)) h.1

end
end Feelite.IndexPreparedRun
