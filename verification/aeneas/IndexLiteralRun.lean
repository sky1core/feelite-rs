import IndexOperand
import IndexCollection
import IndexLowering
import IndexRun

namespace Feelite.IndexLiteralRun

open Aeneas Aeneas.Std
open OperandCall.value (Value Collection CollectionBacking)
open BoundarySpec (Number)
open OutcomeCall.syntax.ast (Expr)
open PowerBudgetExtract.eval.state (Evaluation)
open PowerBudgetExtract.evaluation_context (EvaluationContext)
open LinearIndexExtract.eval.linear (LinearProgram SelectionSite Site Instr)
open LinearIndexExtract.eval.source_eval (Machine evaluate run_next step step_refusal)
open LinearIndexExtract.eval.state (StepBudget)
open StackExtract.iteration.iteration_output (Size)
open IndexInstructions (instructionAt selectionAt Outcome)
open feelite.diagnostic (Span Diagnostic)
open private make from PowerDiagnostics
open IndexCollection (initial singletonSize)
open IndexRun (ReceiverPop oneReceiver read_item zero_base write_and_finish)

noncomputable section

abbrev sizeStack (size : Size) : alloc.vec.Vec Size :=
  alloc.vec.Vec.from [size] (by simp; scalar_tac)

structure CollectionLibrary : Prop where
  domains : StackExtract.core.option.Option.or
    (none : Option feelite.number.render_segments.DigitDomain) none = .ok none
  create : IndexCollection.ArcCreate
  last : ∃ put, LinearIndexExtract.core.slice.Slice.last_mut (sizeStack initial).slice =
    .ok (some initial, put) ∧ put (some singletonSize) = (sizeStack singletonSize).slice
  pop : StackExtract.alloc.vec.Vec.pop alloc.alloc.Global (sizeStack singletonSize) =
    .ok (some singletonSize, alloc.vec.Vec.new _)

  memoryOption : IndexCollection.MemoryOption
  sizes : ∃ header width,
    LinearIndexExtract.core.mem.size_of (CollectionBacking Value) = .ok header ∧
    LinearIndexExtract.core.mem.size_of Value = .ok width
  oneRow : ∀ width, feelite.core.num.Usize.saturating_mul 1#usize width = .ok width

def stepLimit (span : Span) (operation : Str) : Diagnostic :=
  ⟨span, .Borrowed (toStr "RESOURCE_LIMIT"), operation,
    toStr "evaluated expression limit exceeded", none, toStr ""⟩

abbrev Answer := Result (Outcome Value × Evaluation)

def visit (steps : Usize) (s : Evaluation) (span : Span) (operation : Str)
    (next : Usize → Answer) : Answer :=
  match Usize.checked_sub steps 1#usize with
  | some left => next left
  | none => .ok (.Err (.Failure (stepLimit span operation)), s)

inductive CheckedInstr : Instr → Prop
  | beginList : CheckedInstr .BeginCollection
  | input {target slot nameId} : CheckedInstr (.Input target slot nameId)
  | copy {target source} : CheckedInstr (.Copy target source)
  | item {reg} : CheckedInstr (.CheckItem reg)
  | list {target first count} : CheckedInstr (.List target first count)
  | beginIndex {target source id} : CheckedInstr (.Outlined (.BeginIndex target source id))
  | index {target source id} : CheckedInstr (.Outlined (.Index target source id))

theorem step_limit (text : PowerDiagnostics.Text) (p : LinearProgram)
    (site : Site) (operation : Str) (named : site.operation.text p = .ok operation) :
    step_refusal .Limit site p = .ok (.Failure (stepLimit site.span operation)) := by
  simp only [step_refusal, LinearIndexExtract.diagnostic.Diagnostic.new, make text, named,
    feelite.diagnostic.Diagnostic.at_operation, core.convert.IntoFrom.into, text.2.1, Std.bind_ok, stepLimit]
  rfl

theorem visit_run (text : PowerDiagnostics.Text) (s : Evaluation) (p : LinearProgram)
    (m : Machine) (steps : Usize) (site : Site) (operation : Str)
    {ins : Instr} (atSite : instructionAt p m ins site) (checked : CheckedInstr ins)
    (named : site.operation.text p = .ok operation)
    (active : EvaluationContext.is_cancelled s.context = .ok false) (next : Usize → Answer)
    (advance : ∀ left, (IndexRun.initialBudget steps).spend_step s.context = .ok (.Ok (), ⟨left⟩) →
      run_next.answer s p m (IndexRun.initialBudget steps) = next left) :
    run_next.answer s p m (IndexRun.initialBudget steps) = visit steps s site.span operation next := by
  unfold visit
  cases debit : Usize.checked_sub steps 1#usize with
  | some left => exact advance left (IndexRun.initial_guard s steps left active debit)
  | none =>
    have refused := IndexRun.guard_empty s (IndexRun.initialBudget steps) active debit
    obtain ⟨atInstruction, atLocation⟩ := atSite
    rw [run_next.answer_next]
    cases checked <;>
      simp only [step, atInstruction, atLocation, refused, step_limit text p site operation named,
        lift, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
        bind_tc_ok]

def result (s : Evaluation) (steps : Usize) (root receiver child : Expr)
    (b : Bool) (header width : Usize) : Answer :=
  visit steps s receiver.span (toStr "[") fun one =>
  visit one s child.span (toStr "evaluate") fun two =>
  visit two s receiver.span (toStr "[") fun three =>
  visit three s receiver.span (toStr "[") fun four =>
    match IndexCollection.listResult s receiver.span header width (.Boolean b) with
    | (.Err failure, next) => .ok (.Err failure, next)
    | (.Ok _, next) =>
      visit four next root.span (toStr "[") fun five =>
      visit five next root.span (toStr "[") fun _ => .ok (.Ok (.Boolean b), next)

theorem singleton (lib : IndexOperand.Library) (collections : CollectionLibrary)
    (ints : feelite.Feelite.IntegerProjectionPremises.Contracts) (text : PowerDiagnostics.Text)
    (itemsPop : ReceiverPop)
    (s : Evaluation) (steps : Usize) (root receiver child query : Expr) (b : Bool) (n : Number)
    (one : RestatementView.value (RestatementView.stored n).1 = 1)
    (copied : LinearIndexExtract.number.Number.Insts.CoreCloneClone.clone n = .ok n)
    (reads : RestatementView.IsNarrow n ∨ RestatementView.WideReads)
    (active : EvaluationContext.is_cancelled s.context = .ok false) :
    ∃ header width,
      LinearIndexExtract.core.mem.size_of (CollectionBacking Value) = .ok header ∧
      LinearIndexExtract.core.mem.size_of Value = .ok width ∧
      evaluate.answer s (IndexLowering.singletonProgram root receiver child query b n) steps =
        result s steps root receiver child b header width := by
  obtain ⟨header, widthBytes, backing, element⟩ := collections.sizes
  refine ⟨header, widthBytes, backing, element, ?_⟩
  let p := IndexLowering.singletonProgram root receiver child query b n
  change evaluate.answer s p steps = _
  unfold result
  obtain ⟨m, created, pc, base, registers, receivers, sizes⟩ := IndexRun.initial_machine p
  have width : m.registers.val.length = 3 := by rw [registers, List.length_replicate, U32.cast_Usize_val_eq]; rfl
  let i2 := UScalar.cast .Usize 2#u32
  let i1 := UScalar.cast .Usize 1#u32
  let i0 := UScalar.cast .Usize 0#u32
  have offset (r : U32) : (m.base + UScalar.cast .Usize r : Result Usize) =
      .ok (UScalar.cast .Usize r) := base ▸ zero_base r
  let listSite : Site := ⟨receiver.span, .Static (toStr "[")⟩
  let childSite : Site := ⟨child.span, .Static (toStr "evaluate")⟩
  let m1 := {m with pc := 1#u32, collections := sizeStack initial}
  have atBegin : instructionAt p m .BeginCollection listSite := by
    unfold instructionAt
    rw [pc]
    exact ⟨read_item _ _ _ rfl, read_item _ _ _ rfl⟩
  have madeSize : alloc.vec.Vec.push m.collections initial = .ok (sizeStack initial) := by
    rw [sizes]
    unfold alloc.vec.Vec.push
    rw [dite_eq_left (by simp; scalar_tac)]
    rfl
  simp only [evaluate.answer_start, created, IndexRun.initial_budget, Std.bind_ok]
  apply visit_run text s p m steps listSite (toStr "[") atBegin .beginList rfl active
  intro firstLeft admit1
  have beginStep := IndexInstructions.step_begin_collection s p m (IndexRun.initialBudget steps) ⟨firstLeft⟩ listSite 1#u32
    initial (sizeStack initial) atBegin admit1 (by rw [pc]; rfl) IndexCollection.begin_size madeSize
  rw [IndexRun.run_continue s p m m1 _ _ beginStep]
  let m2 := {m1 with pc := 2#u32, registers := m1.registers.set i2 (.Boolean b)}
  have atCopy : instructionAt p m1 (.Copy 2#u32 (.Constant 0#u32)) childSite :=
    ⟨read_item _ _ _ rfl, read_item _ _ _ rfl⟩
  have copiedValue : Machine.read {m1 with pc := 2#u32} p (.Constant 0#u32) =
      .ok (.Boolean b, {m1 with pc := 2#u32}) := by
    apply IndexInstructions.read_literal _ _ _ _ (read_item _ _ _ rfl)
    simp only [LinearIndexExtract.value.Value.Insts.CoreCloneClone.clone,
      core.clone.impls.CloneBool.clone, lift, Std.bind_ok]
  have twoIn : i2.val < m1.registers.val.length := by rw [show m1.registers.val.length = 3 from width]; scalar_tac
  have copiedReg : Machine.write {m1 with pc := 2#u32} 2#u32 (.Boolean b) = .ok m2 :=
    IndexInstructions.write_temporary _ _ _ _ (offset 2#u32) twoIn
  apply visit_run text s p m1 firstLeft childSite (toStr "evaluate") atCopy .copy rfl active
  intro secondLeft admit2
  have copyStep := IndexInstructions.step_copy s p m1 _ m2 (IndexRun.initialBudget firstLeft) ⟨secondLeft⟩
    childSite 2#u32 2#u32 (.Constant 0#u32) (.Boolean b) atCopy admit2 rfl copiedValue copiedReg
  rw [IndexRun.run_continue s p m1 m2 _ _ copyStep]
  let m3 := {m2 with pc := 3#u32, collections := sizeStack singletonSize}
  obtain ⟨check, checked⟩ := IndexCollection.check_boolean b collections.domains
  obtain ⟨put, last, replace⟩ := collections.last
  have atCheck : instructionAt p m2 (.CheckItem 2#u32) listSite :=
    ⟨read_item _ _ _ rfl, read_item _ _ _ rfl⟩
  have item : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Value) m2.registers i2 =
      .ok (.Boolean b) := by
    apply read_item
    have inside : i2.val < (m1.registers.set i2 (.Boolean b)).length := by rwa [alloc.vec.Vec.set_length]
    have v := alloc.vec.Vec.getElem_set_eq _ m1.registers i2 (.Boolean b) inside
    change (m1.registers.set i2 (.Boolean b)).val[(2#u32).val]? = _
    rw [← U32.cast_Usize_val_eq, List.getElem?_eq_getElem inside]
    exact congrArg some v
  apply visit_run text s p m2 secondLeft listSite (toStr "[") atCheck .item rfl active
  intro thirdLeft admit3
  have checkStep := IndexInstructions.step_check_item s p m2 (IndexRun.initialBudget secondLeft) ⟨thirdLeft⟩
    listSite 2#u32 3#u32 i2 (.Boolean b) initial singletonSize (sizeStack initial).slice (fun slice => ⟨slice⟩)
    put (.Ok ()) atCheck admit3 rfl (offset 2#u32) item rfl last check
  simp only [replace] at checkStep
  rw [IndexRun.run_continue s p m2 m3 _ _ checkStep]
  let m4 := {m3 with pc := 4#u32, registers := m3.registers.set i2 .Null}
  have takeBool : Machine.take_temp {m3 with pc := 4#u32} 2#u32 = .ok (.Boolean b, m4) := by
    have inside : i2.val < m3.registers.val.length := by
      change i2.val < (m1.registers.set i2 (.Boolean b)).length
      rwa [alloc.vec.Vec.set_length]
    have saved := alloc.vec.Vec.getElem_set_eq _ m1.registers i2 (.Boolean b) inside
    have taken := IndexInstructions.take_temporary {m3 with pc := 4#u32} 2#u32 i2 (offset 2#u32) inside
    rw [show m3.registers.val[i2.val] = .Boolean b from saved] at taken
    exact taken
  have less (a b : U32) : core.cmp.PartialOrdU32.lt a b = .ok (decide (a.val < b.val)) := rfl
  have first : IndexCollection.nextRegister ⟨2#u32, 3#u32⟩ =
      .ok (some 2#u32, ⟨3#u32, 3#u32⟩) := by
    obtain ⟨⟨tag, rest⟩, run, value, start, stop⟩ := NumberInputs.checked
      (core.iter.range.IteratorRange.next_UScalar_some_spec (cloneInst := core.clone.CloneU32) (fun (_ : U32) => rfl) less
        ⟨2#u32, 3#u32⟩ (by scalar_tac))
    have same : rest = ⟨3#u32, 3#u32⟩ := by
      cases rest
      simp_all
      apply UScalar.eq_of_val_eq
      scalar_tac
    rw [show IndexCollection.nextRegister ⟨2#u32, 3#u32⟩ = .ok (tag, rest) from run, value, same]
  have endRange : IndexCollection.nextRegister ⟨3#u32, 3#u32⟩ =
      .ok (none, ⟨3#u32, 3#u32⟩) := by
    obtain ⟨⟨tag, rest⟩, run, value, same⟩ := NumberInputs.checked
      (core.iter.range.IteratorRange.next_UScalar_none_spec (cloneInst := core.clone.CloneU32) less
        ⟨3#u32, 3#u32⟩ (by scalar_tac))
    simpa only [value, same] using run
  have room : ([.Boolean b] : List Value).length < Usize.max := by simp; scalar_tac
  obtain ⟨rows, rowOrder, taken⟩ := IndexCollection.take_checked
    {m3 with pc := 4#u32} m4 2#u32 1#u32 3#u32 [.Boolean b] singletonSize
    (alloc.vec.Vec.new _) rfl (.more first takeBool (.done endRange)) collections.pop room s receiver.span
  let items : Collection Value := ⟨⟨⟨rows, singletonSize.layout⟩⟩⟩
  let popped := {m4 with collections := alloc.vec.Vec.new _}
  let m5 := {popped with registers := popped.registers.set i1 (.List items)}
  have atList : instructionAt p m3 (.List 1#u32 2#u32 1#u32) listSite :=
    ⟨read_item _ _ _ rfl, read_item _ _ _ rfl⟩
  have length : rows.len = 1#usize := by
    apply UScalar.eq_of_val_eq
    change rows.val.length = 1
    simp only [rowOrder, List.length_singleton]
  have built := IndexCollection.built_list text collections.memoryOption collections.create
    s receiver.span rows singletonSize (rowOrder ▸ checked) (rowOrder ▸ room)
    header widthBytes widthBytes backing element (length ▸ collections.oneRow widthBytes)
  rw [built, Std.bind_ok] at taken
  apply visit_run text s p m3 thirdLeft listSite (toStr "[") atList .list rfl active
  intro fourthLeft admit4
  have listStep (outcome : Outcome Value) (next : Evaluation)
      (made : IndexCollection.listResult s receiver.span header widthBytes (.List items) = (outcome, next)) :=
    IndexInstructions.step_list s next p m3 popped (IndexRun.initialBudget thirdLeft) ⟨fourthLeft⟩
      listSite 1#u32 2#u32 1#u32 4#u32 outcome atList admit4 rfl (by rw [taken, made]; rfl)
  have oneIn : i1.val < popped.registers.val.length := by
    simp [popped, m4, m3, m2, m1, width, i1]
  have written : popped.write 1#u32 (.List items) = .ok m5 :=
    IndexInstructions.write_temporary _ _ _ _ (offset 1#u32) oneIn
  generalize headerPaid : IndexCollection.charge s receiver.span header = headerResult
  obtain ⟨headerOutcome, afterHeader⟩ := headerResult
  cases headerOutcome with
  | Err failure =>
    have built := listStep (.Err failure) afterHeader (by simp only [IndexCollection.listResult, headerPaid])
    rw [run_next.answer_next, built]
    simp [IndexCollection.listResult, headerPaid, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  | Ok headerOk =>
    cases headerOk
    generalize rowsPaid : IndexCollection.charge afterHeader receiver.span widthBytes = rowResult
    obtain ⟨rowOutcome, afterRows⟩ := rowResult
    cases rowOutcome with
    | Err failure =>
      have built := listStep (.Err failure) afterRows (by simp only [IndexCollection.listResult, headerPaid, rowsPaid])
      rw [run_next.answer_next, built]
      simp [IndexCollection.listResult, headerPaid, rowsPaid, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    | Ok rowOk =>
      cases rowOk
      have built := listStep (.Ok (.List items)) afterRows (by simp only [IndexCollection.listResult, headerPaid, rowsPaid])
      conv => lhs; rw [run_next.answer_next, built]
      simp only [written, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
        IndexCollection.listResult, headerPaid, rowsPaid]
      have preserves (initial final : Evaluation) (amount : Usize)
          (paid : IndexCollection.charge initial receiver.span amount = (.Ok (), final)) :
          final.context = initial.context := by
        unfold IndexCollection.charge at paid
        split at paid
        · cases (Prod.mk.inj paid).1
        · rw [← (Prod.mk.inj paid).2]
      have continuing : EvaluationContext.is_cancelled afterRows.context = .ok false := by
        rw [preserves _ _ _ rowsPaid, preserves _ _ _ headerPaid]
        exact active
      let point : SelectionSite := ⟨receiver.span, query.span, 6#u32⟩
      have atPoint : selectionAt p 0#u32 point := read_item _ _ _ rfl
      let read := {m5 with pc := 5#u32, registers := m5.registers.set i1 .Null}
      let m6 := {read with index_receivers := oneReceiver items}
      have recv : Machine.read {m5 with pc := 5#u32} p (.Temp 1#u32) = .ok (.List items, read) := by
        have inside : i1.val < m5.registers.val.length := by simpa [m5] using oneIn
        have saved := alloc.vec.Vec.getElem_set_eq _ popped.registers i1 (.List items) inside
        have taken := IndexInstructions.take_temporary {m5 with pc := 5#u32} 1#u32 i1 (offset 1#u32) inside
        rw [show m5.registers.val[i1.val] = .List items from saved] at taken
        simpa only [Machine.read] using taken
      have receiverPush : alloc.vec.Vec.push read.index_receivers items = .ok (oneReceiver items) := by
        change alloc.vec.Vec.push m.index_receivers items = _
        rw [receivers]
        unfold alloc.vec.Vec.push
        rw [dite_eq_left (by simp; scalar_tac)]
        rfl
      have atReceiver : instructionAt p m5 (.Outlined (.BeginIndex 0#u32 (.Temp 1#u32) 0#u32)) p.origin :=
        ⟨read_item _ _ _ rfl, read_item _ _ _ rfl⟩
      let m7 := {m6 with pc := 6#u32, index_receivers := alloc.vec.Vec.new _}
      have selector : Machine.read m7 p (.Constant 1#u32) = .ok (.Number n, m7) := by
        apply IndexInstructions.read_literal _ _ _ _ (read_item _ _ _ rfl)
        have copy : LinearIndexExtract.number.Number.Insts.CoreCloneClone.clone n = .ok n :=
          copied
        simp only [LinearIndexExtract.value.Value.Insts.CoreCloneClone.clone, copy, Std.bind_ok]
      have atIndex : instructionAt p m6 (.Outlined (.Index 0#u32 (.Constant 1#u32) 0#u32)) p.origin :=
        ⟨read_item _ _ _ rfl, read_item _ _ _ rfl⟩
      have selected : IndexOperand.answer query (toStr "[") (IndexOperand.rows items).val (.Number n) =
          .Ok (.Boolean b) := by
        simp [IndexOperand.answer, IndexOperand.rows, items, alloc.vec.Vec.deref, rowOrder, one,
          IntegerProjection.Within, IndexOperand.select]
      have outIn : i0.val < m7.registers.val.length := by
        simp [m7, m6, read, m5, popped, m4, m3, m2, m1, width, i0]
      apply visit_run text afterRows p m5 fourthLeft p.origin (toStr "[") atReceiver .beginIndex rfl continuing
      intro fifthLeft admit5
      rw [IndexRun.begin_list_then afterRows p m5 read (IndexRun.initialBudget fourthLeft) ⟨fifthLeft⟩
        0#u32 0#u32 5#u32 (.Temp 1#u32) p.origin point items (oneReceiver items)
        atReceiver admit5 rfl atPoint recv rfl receiverPush]
      apply visit_run text afterRows p m6 fifthLeft p.origin (toStr "[") atIndex .index rfl continuing
      intro sixthLeft admit6
      rw [← selected]
      have canRead : (match (generalizing := false) (.Number n : Value) with
          | .Number (.Wide _) => RestatementView.WideReads | _ => True) := by
        cases n with
        | Narrow _ => trivial
        | Wide _ => exact reads.resolve_left id
      have copiedResult : (match (generalizing := false)
          IndexOperand.answer query (toStr "[") (IndexOperand.rows items).val (.Number n) with
          | .Ok (.Number (.Wide ptr)) => RestatementView.WideCopyValue ∧ RestatementView.CloneReturns ptr
          | _ => True) := by rw [selected]; trivial
      exact IndexRun.selected_answer lib text ints afterRows p m6 m7 (IndexRun.initialBudget fifthLeft) ⟨sixthLeft⟩ 0#u32 0#u32 6#u32
        (.Constant 1#u32) p.origin point query items (alloc.vec.Vec.new _) (.Number n) (toStr "[") atIndex
        admit6 rfl atPoint (itemsPop items) selector rfl rfl canRead copiedResult
        (fun v _ => write_and_finish p m7 7#u32 v (offset 0#u32) outIn
          ⟨read_item _ _ _ rfl, read_item _ _ _ rfl⟩ rfl)

end
end Feelite.IndexLiteralRun
