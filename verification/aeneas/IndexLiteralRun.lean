import IndexOperand
import IndexCollection
import IndexLowering
import IndexRun

namespace Feelite.IndexLiteralRun

open Aeneas Aeneas.Std
open OperandCall.value (Value Collection)
open BoundarySpec (Number)
open OutcomeCall.syntax.ast (Expr)
open PowerBudgetExtract.eval.state (Evaluation)
open PowerBudgetExtract.evaluation_context (EvaluationContext)
open LinearIndexExtract.eval.linear (LinearProgram SelectionSite Site)
open LinearIndexExtract.eval.source_eval (Machine evaluate)
open LinearIndexExtract.eval.state (StepBudget)
open StackExtract.iteration.iteration_output (Size)
open IndexInstructions (instructionAt selectionAt)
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

theorem singleton (lib : IndexOperand.Library) (collections : CollectionLibrary)
    (ints : feelite.Feelite.IntegerProjectionPremises.Contracts) (text : PowerDiagnostics.Text)
    (itemsPop : ReceiverPop)
    (s : Evaluation) (root receiver child query : Expr) (b : Bool) (n : Number)
    (one : RestatementView.value (RestatementView.stored n).1 = 1)
    (copied : LinearIndexExtract.number.Number.Insts.CoreCloneClone.clone n = .ok n)
    (reads : RestatementView.IsNarrow n ∨ RestatementView.WideReads)
    (active : EvaluationContext.is_cancelled s.context = .ok false) :
    evaluate.answer s (IndexLowering.singletonProgram root receiver child query b n) =
      .ok (.Ok (.Boolean b), s) := by
  let p := IndexLowering.singletonProgram root receiver child query b n
  change evaluate.answer s p = _
  obtain ⟨m, created, pc, base, registers, receivers, sizes⟩ := IndexRun.initial_machine p
  let budget := IndexRun.initialBudget
  have room := IndexRun.initial_room
  obtain ⟨b1, admit1, debit1⟩ := IndexRun.admitted s budget (by dsimp [budget]; omega) active
  obtain ⟨b2, admit2, debit2⟩ := IndexRun.admitted s b1 (by dsimp [budget] at debit1; omega) active
  obtain ⟨b3, admit3, debit3⟩ := IndexRun.admitted s b2 (by dsimp [budget] at debit1; omega) active
  obtain ⟨b4, admit4, debit4⟩ := IndexRun.admitted s b3 (by dsimp [budget] at debit1; omega) active
  obtain ⟨b5, admit5, debit5⟩ := IndexRun.admitted s b4 (by dsimp [budget] at debit1; omega) active
  obtain ⟨b6, admit6, _⟩ := IndexRun.admitted s b5 (by dsimp [budget] at debit1; omega) active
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
  have beginStep := IndexInstructions.step_begin_collection s p m budget b1 listSite 1#u32
    initial (sizeStack initial) atBegin admit1 (by rw [pc]; rfl) IndexCollection.begin_size madeSize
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
  have copyStep := IndexInstructions.step_copy s p m1 _ m2 b1 b2 childSite 2#u32 2#u32
    (.Constant 0#u32) (.Boolean b) atCopy admit2 rfl copiedValue copiedReg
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
  have checkStep := IndexInstructions.step_check_item s p m2 b2 b3 listSite 2#u32 3#u32 i2
    (.Boolean b) initial singletonSize (sizeStack initial).slice (fun slice => ⟨slice⟩) put (.Ok ())
    atCheck admit3 rfl (offset 2#u32) item rfl last check
  simp only [replace] at checkStep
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
  obtain ⟨rows, rowOrder, built⟩ := IndexCollection.take_checked collections.create
    {m3 with pc := 4#u32} m4 2#u32 1#u32 3#u32 [.Boolean b] singletonSize
    (alloc.vec.Vec.new _) checked rfl (.more first takeBool (.done endRange)) collections.pop
  let items : Collection Value := ⟨⟨⟨rows, singletonSize.layout⟩⟩⟩
  let popped := {m4 with collections := alloc.vec.Vec.new _}
  let m5 := {popped with registers := popped.registers.set i1 (.List items)}
  have atList : instructionAt p m3 (.List 1#u32 2#u32 1#u32) listSite :=
    ⟨read_item _ _ _ rfl, read_item _ _ _ rfl⟩
  have oneIn : i1.val < popped.registers.val.length := by
    simp [popped, m4, m3, m2, m1, width, i1]
  have listStep := IndexInstructions.step_list s p m3 popped m5 b3 b4 listSite 1#u32 2#u32 1#u32
    4#u32 (.List items) atList admit4 rfl built
    (IndexInstructions.write_temporary _ _ _ _ (offset 1#u32) oneIn)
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
  simp only [evaluate.answer_start, created, IndexRun.initial_budget, Std.bind_ok]
  rw [IndexRun.run_continue s p m m1 budget b1 beginStep,
    IndexRun.run_continue s p m1 m2 b1 b2 copyStep,
    IndexRun.run_continue s p m2 m3 b2 b3 checkStep,
    IndexRun.run_continue s p m3 m5 b3 b4 listStep,
    IndexRun.begin_list_then s p m5 read b4 b5 0#u32 0#u32 5#u32 (.Temp 1#u32) p.origin
      point items (oneReceiver items) atReceiver admit5 rfl atPoint recv rfl receiverPush, ← selected]
  have canRead : (match (generalizing := false) (.Number n : Value) with
      | .Number (.Wide _) => RestatementView.WideReads | _ => True) := by
    cases n with
    | Narrow _ => trivial
    | Wide _ => exact reads.resolve_left id
  have copiedResult : (match (generalizing := false)
      IndexOperand.answer query (toStr "[") (IndexOperand.rows items).val (.Number n) with
      | .Ok (.Number (.Wide ptr)) => RestatementView.WideCopyValue ∧ RestatementView.CloneReturns ptr
      | _ => True) := by rw [selected]; trivial
  exact IndexRun.selected_answer lib text ints s p m6 m7 b5 b6 0#u32 0#u32 6#u32
    (.Constant 1#u32) p.origin point query items (alloc.vec.Vec.new _) (.Number n) (toStr "[") atIndex
    admit6 rfl atPoint (itemsPop items) selector rfl rfl canRead copiedResult
    (fun v _ => write_and_finish p m7 7#u32 v (offset 0#u32) outIn
      ⟨read_item _ _ _ rfl, read_item _ _ _ rfl⟩ rfl)

end
end Feelite.IndexLiteralRun
