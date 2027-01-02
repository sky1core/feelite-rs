import IndexOperand
import IndexInstructions
import IndexSelection
import OrderingHost

namespace Feelite.IndexRun

open Aeneas Aeneas.Std
open OperandCall.value (Value Collection)
open PowerBudgetExtract.eval.state (Evaluation)
open PowerBudgetExtract.evaluation_context (EvaluationContext)
open LinearIndexExtract.eval.linear (LinearProgram Operand Site)
open LinearIndexExtract.eval.source_eval (Machine evaluate run_next step step_refusal)
open LinearIndexExtract.eval.state (StepBudget)
open IndexInstructions

noncomputable section

private theorem run_stop (s : Evaluation) (p : LinearProgram)
    (m next : Machine) (b left : StepBudget) (failure : Failure)
    (refused : step s p m b = .ok (.Err failure, s, next, left)) :
    run_next.answer s p m b = .ok (.Err failure, s) := by
  rw [run_next.answer_next]
  simp only [refused, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
    bind_tc_ok]

theorem run_continue (s : Evaluation) (p : LinearProgram)
    (m next : Machine) (b left : StepBudget)
    (moved : step s p m b = .ok (.Ok .Continue, s, next, left)) :
    run_next.answer s p m b = run_next.answer s p next left := by
  conv => lhs; rw [run_next.answer_next]
  simp only [moved, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]

def Finishes (p : LinearProgram) (m : Machine) (dest : U32) (v : Value) : Prop :=
  ∃ (site : Site) (pc : U32) (cleared : Machine), instructionAt p m (.Finish dest) site ∧
    (m.pc + 1#u32 : Result U32) = .ok pc ∧ Machine.take_temp {m with pc} dest = .ok (v, cleared)

private theorem run_finish (s : Evaluation) (p : LinearProgram)
    (m : Machine) (b : StepBudget) (dest : U32) (v : Value) (finishes : Finishes p m dest v) :
    run_next.answer s p m b = .ok (.Ok v, s) := by
  obtain ⟨site, pc, cleared, atSite, advance, take⟩ := finishes
  rw [run_next.answer_next]
  simp only [step_finish s p m b site dest pc atSite advance, take, Std.bind_ok,
    Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]

theorem null_receiver (s : Evaluation) (p : LinearProgram)
    (m read written : Machine) (b left : StepBudget) (dest id pc : U32) (operand : Operand)
    (site : Site) (point : LinearIndexExtract.eval.linear.SelectionSite)
    (atSite : instructionAt p m (.Outlined (.BeginIndex dest operand id)) site)
    (admitted : b.spend_step s.context = .ok (.Ok (), left))
    (advance : (m.pc + 1#u32 : Result U32) = .ok pc)
    (slot : selectionAt p id point)
    (readReceiver : Machine.read {m with pc} p operand = .ok (.Null, read))
    {operation : Str} (label : site.operation.text p = .ok operation)
    (write : read.write dest .Null = .ok written)
    (finishes : Finishes p {written with pc := point.done} dest .Null) :
    run_next.answer s p m b = .ok (.Ok .Null, s) := by
  have started : step s p m b = .ok (.Ok .Continue, s, {written with pc := point.done}, left) := by
    rw [step_beginIndex s p m b site dest id operand atSite]
    simp only [afterOutlined, admitted, advance,
      begin_null s p {m with pc} read written site point dest id operand slot readReceiver label write,
      Std.bind_ok, Std.uncurry_apply_pair]
  rw [run_continue s p m _ b left started]
  exact run_finish s p _ left dest .Null finishes

theorem selected (s : Evaluation) (p : LinearProgram)
    (m read : Machine) (b left : StepBudget) (dest id pc : U32) (operand : Operand)
    (site : Site) (point : LinearIndexExtract.eval.linear.SelectionSite)
    (items : OperandCall.value.Collection Value) (remaining : alloc.vec.Vec (OperandCall.value.Collection Value))
    (selector : Value) (operation : Str) (result : Outcome Value)
    (atSite : instructionAt p m (.Outlined (.Index dest operand id)) site)
    (admitted : b.spend_step s.context = .ok (.Ok (), left))
    (advance : (m.pc + 1#u32 : Result U32) = .ok pc)
    (slot : selectionAt p id point)
    (pop : StackExtract.alloc.vec.Vec.pop alloc.alloc.Global m.index_receivers = .ok (some items, remaining))
    (readSelector : Machine.read {m with pc, index_receivers := remaining} p operand = .ok (selector, read))
    (label : site.operation.text p = .ok operation)
    (boundary : LinearIndexExtract.eval.source_eval.finish_filter_index point.selector operation items selector =
      .ok result)
    (finishes : ∀ v, result = .Ok v →
      ∃ written, read.write dest v = .ok written ∧ Finishes p written dest v) :
    run_next.answer s p m b = .ok (result, s) := by
  have operandStep := index_operand s p {m with pc} read site point dest id operand
    selector operation items remaining slot pop readSelector label
  have instruction := step_index s p m b site dest id operand atSite
  rw [afterOutlined] at instruction
  simp only [admitted, advance, Std.bind_ok, Std.uncurry_apply_pair, operandStep, boundary] at instruction
  cases result with
  | Err failure =>
    simp only [Std.bind_ok, Std.uncurry_apply_pair] at instruction
    exact run_stop s p m read b left failure instruction
  | Ok v =>
    obtain ⟨written, saved, done⟩ := finishes v rfl
    simp only [saved, Std.bind_ok, Std.uncurry_apply_pair] at instruction
    rw [run_continue s p m written b left instruction]
    exact run_finish s p written left dest v done

private theorem selectionReturned
    (run : Result (BoundarySpec.Outcome Value)) (expected : BoundarySpec.Outcome Value)
    (checked : match expected with
      | .Ok (.Number (.Wide ptr)) => RestatementView.WideCopyValue →
          RestatementView.Run (RestatementView.CloneReturns ptr) run (· = expected)
      | _ => run = .ok expected)
    (copies : match (generalizing := false) expected with
      | .Ok (.Number (.Wide ptr)) => RestatementView.WideCopyValue ∧ RestatementView.CloneReturns ptr
      | _ => True) :
    run = .ok expected := by
  cases expected with
  | Err _ => exact checked
  | Ok v =>
    cases v with
    | Number n =>
      cases n with
      | Narrow _ => exact checked
      | Wide ptr =>
        have returned := checked copies.1
        obtain ⟨result, hr⟩ := returned.2 copies.2
        exact returned.1 result hr ▸ hr
    | _ => exact checked


theorem selected_answer_run (lib : IndexOperand.Library) (text : PowerDiagnostics.Text)
    (ints : feelite.Feelite.IntegerProjectionPremises.Contracts)
    (s : Evaluation) (p : LinearProgram) (m read : Machine) (b left : StepBudget)
    (dest id pc : U32) (operand : Operand) (site : Site)
    (point : LinearIndexExtract.eval.linear.SelectionSite) (selector : OutcomeCall.syntax.ast.Expr)
    (items : OperandCall.value.Collection Value)
    (remaining : alloc.vec.Vec (OperandCall.value.Collection Value))
    (value : Value) (operation : Str)
    (atSite : instructionAt p m (.Outlined (.Index dest operand id)) site)
    (admitted : b.spend_step s.context = .ok (.Ok (), left))
    (advance : (m.pc + 1#u32 : Result U32) = .ok pc)
    (slot : selectionAt p id point)
    (pop : StackExtract.alloc.vec.Vec.pop alloc.alloc.Global m.index_receivers = .ok (some items, remaining))
    (readSelector : Machine.read {m with pc, index_receivers := remaining} p operand = .ok (value, read))
    (sourceSpan : point.selector = selector.span)
    (label : site.operation.text p = .ok operation)
    (reads : match (generalizing := false) value with | .Number (.Wide _) => RestatementView.WideReads | _ => True)
    (copies : match (generalizing := false) IndexOperand.answer selector operation (IndexOperand.rows items).val value with
      | .Ok (.Number (.Wide _)) => RestatementView.WideCopyValue
      | _ => True)
    (finishes : ∀ v, IndexOperand.answer selector operation (IndexOperand.rows items).val value = .Ok v →
      ∃ written, read.write dest v = .ok written ∧ Finishes p written dest v) :
    RestatementView.Run
      (OrderingEvaluation.ValueCopyReturns (match IndexOperand.answer selector operation
          (IndexOperand.rows items).val value with | .Ok selected => selected | .Err _ => .Null))
      (run_next.answer s p m b)
      (· = (IndexOperand.answer selector operation (IndexOperand.rows items).val value, s)) := by
  let expected := IndexOperand.answer selector operation (IndexOperand.rows items).val value
  let boundary := LinearIndexExtract.eval.source_eval.finish_filter_index point.selector operation items value
  have boundaryRun : RestatementView.Run
      (OrderingEvaluation.ValueCopyReturns (match expected with | .Ok v => v | .Err _ => .Null))
      boundary (· = expected) := by
    have spec := IndexSelection.selected ints lib text selector operation items value reads
    dsimp only at spec
    rw [← sourceSpan] at spec
    change (match (generalizing := false) expected with
      | .Ok (.Number (.Wide ptr)) => RestatementView.WideCopyValue →
          RestatementView.Run (RestatementView.CloneReturns ptr) boundary (· = expected)
      | _ => boundary = .ok expected) at spec
    change (match (generalizing := false) expected with
      | .Ok (.Number (.Wide _)) => RestatementView.WideCopyValue
      | _ => True) at copies
    generalize expected = output at spec copies ⊢
    cases output with
    | Err _ => exact OrderingEvaluation.run_of_eq spec
    | Ok v =>
      cases v with
      | Number n =>
        cases n with
        | Narrow _ => exact OrderingEvaluation.run_of_eq spec
        | Wide ptr => exact spec copies
      | _ => exact OrderingEvaluation.run_of_eq spec
  have evaluateWith (ran : boundary = .ok expected) :=
    selected s p m read b left dest id pc operand site point items remaining
      value operation _ atSite admitted advance slot pop readSelector label ran finishes
  constructor
  · intro out actual
    have returned := actual
    have operandStep := index_operand s p {m with pc} read site point dest id operand
      value operation items remaining slot pop readSelector label
    have instruction := step_index s p m b site dest id operand atSite
    rw [afterOutlined] at instruction
    simp only [admitted, advance, Std.bind_ok, Std.uncurry_apply_pair,
      operandStep, Std.bind_assoc] at instruction
    rw [run_next.answer_next, instruction] at returned
    simp only [Std.bind_assoc] at returned
    obtain ⟨result, ran, _⟩ := NumberStorageProof.bind_returned returned
    change boundary = .ok result at ran
    rw [boundaryRun.1 result ran] at ran
    exact Result.ok_injective (actual.symm.trans (evaluateWith ran))
  · intro required
    obtain ⟨result, ran⟩ := boundaryRun.2 required
    rw [boundaryRun.1 result ran] at ran
    exact ⟨_, evaluateWith ran⟩


theorem selected_answer (lib : IndexOperand.Library) (text : PowerDiagnostics.Text)
    (ints : feelite.Feelite.IntegerProjectionPremises.Contracts)
    (s : Evaluation) (p : LinearProgram) (m read : Machine) (b left : StepBudget)
    (dest id pc : U32) (operand : Operand) (site : Site)
    (point : LinearIndexExtract.eval.linear.SelectionSite) (selector : OutcomeCall.syntax.ast.Expr)
    (items : OperandCall.value.Collection Value)
    (remaining : alloc.vec.Vec (OperandCall.value.Collection Value))
    (value : Value) (operation : Str)
    (atSite : instructionAt p m (.Outlined (.Index dest operand id)) site)
    (admitted : b.spend_step s.context = .ok (.Ok (), left))
    (advance : (m.pc + 1#u32 : Result U32) = .ok pc)
    (slot : selectionAt p id point)
    (pop : StackExtract.alloc.vec.Vec.pop alloc.alloc.Global m.index_receivers = .ok (some items, remaining))
    (readSelector : Machine.read {m with pc, index_receivers := remaining} p operand = .ok (value, read))
    (sourceSpan : point.selector = selector.span)
    (label : site.operation.text p = .ok operation)
    (reads : match (generalizing := false) value with | .Number (.Wide _) => RestatementView.WideReads | _ => True)
    (copies : match (generalizing := false) IndexOperand.answer selector operation (IndexOperand.rows items).val value with
      | .Ok (.Number (.Wide ptr)) => RestatementView.WideCopyValue ∧ RestatementView.CloneReturns ptr
      | _ => True)
    (finishes : ∀ v, IndexOperand.answer selector operation (IndexOperand.rows items).val value = .Ok v →
      ∃ written, read.write dest v = .ok written ∧ Finishes p written dest v) :
    run_next.answer s p m b = .ok (IndexOperand.answer selector operation (IndexOperand.rows items).val value, s) := by
  have boundary := selectionReturned _ _
    (IndexSelection.selected ints lib text selector operation items value reads) copies
  rw [← sourceSpan] at boundary
  exact selected s p m read b left dest id pc operand site point items remaining
    value operation _ atSite admitted advance slot pop readSelector label boundary finishes


theorem copy_returned (v : Value) {result : Value}
    (copied : OrderingEvaluation.cloneValue v = .ok result) :
    OrderingEvaluation.ValueCopyReturns v := by
  cases v with
  | Number n =>
    cases n with
    | Narrow _ => trivial
    | Wide ptr =>
      rw [OrderingEvaluation.numeric_copy_call] at copied
      obtain ⟨_, clone, _⟩ := NumberStorageProof.bind_returned copied
      simp only [LinearExactExtract.number.Number.Insts.CoreCloneClone.clone,
        LinearExactExtract.number.Repr.Insts.CoreCloneClone.clone,
        Std.bind_assoc, Std.bind_ok] at clone
      obtain ⟨q, ran, _⟩ := NumberStorageProof.bind_returned clone
      exact ⟨q, ran⟩
  | _ => trivial

theorem host_returned (s : Evaluation) (p : LinearProgram)
    (m : Machine) (b left : StepBudget) (site : Site)
    (dest slot nameId pc : U32) (label : Str) (v : Value)
    (atSite : instructionAt p m (.Input dest slot nameId) site)
    (admitted : b.spend_step s.context = .ok (.Ok (), left))
    (advance : (m.pc + 1#u32 : Result U32) = .ok pc)
    (lookup : (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (OperandCall.alloc.rcs.arc.Arc Str))
      p.names (UScalar.cast .Usize nameId) >>= OrderingEvaluation.readName) = .ok label)
    (found : OrderingEvaluation.Reads s.input (UScalar.cast .Usize slot) (some v))
    {result : Outcome Value × Evaluation}
    (ran : run_next.answer s p m b = .ok result) : OrderingEvaluation.ValueCopyReturns v := by
  rw [run_next.answer_next, step_input s p m b left site dest slot nameId pc label
    atSite admitted advance lookup, OrderingEvaluation.host_copy s site.span _ label found] at ran
  simp only [Std.bind_assoc, Std.bind_ok] at ran
  obtain ⟨_, copied, _⟩ := NumberStorageProof.bind_returned ran
  exact copy_returned v copied

theorem constant_returned (m : Machine) (p : LinearProgram) (index : U32)
    (value : Value)
    (entry : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Value)
      p.constants (UScalar.cast .Usize index) = .ok value)
    {result : Value × Machine} (ran : m.read p (.Constant index) = .ok result) :
    OrderingEvaluation.ValueCopyReturns value := by
  simp only [Machine.read, lift, entry, Std.bind_ok] at ran
  cases value with
  | Number n =>
    obtain ⟨v, copied, _⟩ := NumberStorageProof.bind_returned ran
    exact copy_returned (.Number n) (show OrderingEvaluation.cloneValue (.Number n) = .ok v from copied)
  | _ => trivial

theorem index_read_returned (s : Evaluation) (p : LinearProgram)
    (m : Machine) (b left : StepBudget) (dest id pc : U32) (operand : Operand)
    (site : Site) (point : LinearIndexExtract.eval.linear.SelectionSite)
    (items : OperandCall.value.Collection Value) (remaining : alloc.vec.Vec (OperandCall.value.Collection Value))
    (atSite : instructionAt p m (.Outlined (.Index dest operand id)) site)
    (admitted : b.spend_step s.context = .ok (.Ok (), left))
    (advance : (m.pc + 1#u32 : Result U32) = .ok pc)
    (slot : selectionAt p id point)
    (pop : StackExtract.alloc.vec.Vec.pop alloc.alloc.Global m.index_receivers = .ok (some items, remaining))
    {result : Outcome Value × Evaluation}
    (ran : run_next.answer s p m b = .ok result) :
    ∃ r, Machine.read {m with pc, index_receivers := remaining} p operand = .ok r := by
  unfold selectionAt at slot
  rw [run_next.answer_next, step_index s p m b site dest id operand atSite] at ran
  simp only [afterOutlined, admitted, advance, Std.bind_ok, LinearIndexExtract.eval.source_eval.step_outlined, lift, slot, pop,
    Std.uncurry_apply_pair, core.option.Option.expect, Result.ofOption, Std.bind_assoc] at ran
  obtain ⟨r, read, _⟩ := NumberStorageProof.bind_returned ran
  exact ⟨r, read⟩

theorem host_missing (text : PowerDiagnostics.Text) (s : Evaluation) (p : LinearProgram)
    (m : Machine) (b left : StepBudget) (site : Site)
    (dest slot nameId pc : U32) (label : Str)
    (atSite : instructionAt p m (.Input dest slot nameId) site)
    (admitted : b.spend_step s.context = .ok (.Ok (), left))
    (advance : (m.pc + 1#u32 : Result U32) = .ok pc)
    (lookup : (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (OperandCall.alloc.rcs.arc.Arc Str))
      p.names (UScalar.cast .Usize nameId) >>= OrderingEvaluation.readName) = .ok label)
    (absent : OrderingEvaluation.Reads s.input (UScalar.cast .Usize slot) none) :
    run_next.answer s p m b =
      .ok (.Err (.SemanticStop (OrderingEvaluation.missing site.span label)), s) := by
  apply run_stop s p m {m with pc} b left
  rw [step_input s p m b left site dest slot nameId pc label atSite admitted advance lookup]
  rw [OrderingEvaluation.host_absent text s site.span _ label absent]
  simp only [Std.bind_ok, OrderingEvaluation.lookupResult]

theorem host_then (share : OrderingEvaluation.SharedCopy)
    (text : PowerDiagnostics.Text) (s : Evaluation) (p : LinearProgram)
    (m next : Machine) (b left : StepBudget) (site : Site)
    (dest slot nameId pc : U32) (label : Str) (v : Value)
    (atSite : instructionAt p m (.Input dest slot nameId) site)
    (admitted : b.spend_step s.context = .ok (.Ok (), left))
    (advance : (m.pc + 1#u32 : Result U32) = .ok pc)
    (lookup : (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (OperandCall.alloc.rcs.arc.Arc Str))
      p.names (UScalar.cast .Usize nameId) >>= OrderingEvaluation.readName) = .ok label)
    (found : OrderingEvaluation.Reads s.input (UScalar.cast .Usize slot) (some v))
    (returns : OrderingEvaluation.ValueCopyReturns v)
    (content : OrderingEvaluation.ValueCopyContent v)
    (write : Machine.write {m with pc} dest v = .ok next) :
    run_next.answer s p m b = run_next.answer s p next left := by
  apply run_continue s p m next b left
  rw [step_input s p m b left site dest slot nameId pc label atSite admitted advance lookup]
  simp only [OrderingEvaluation.host share text s site.span _ label found returns content,
    OrderingEvaluation.lookupResult, write, Std.bind_ok]

theorem host_refused (s : Evaluation) (p : LinearProgram) (m : Machine)
    (b budget : StepBudget) (site : Site) (dest slot nameId : U32)
    (refusal : LinearIndexExtract.eval.state.StepRefusal) (failure : Failure)
    (atSite : instructionAt p m (.Input dest slot nameId) site)
    (closed : b.spend_step s.context = .ok (.Err refusal, budget))
    (error : step_refusal refusal site p = .ok failure) :
    run_next.answer s p m b = .ok (.Err failure, s) := by
  apply run_stop s p m m b budget
  rw [step_input_refused s p m b budget site dest slot nameId refusal atSite closed]
  simp only [error, Std.bind_ok]

theorem begin_list_then (s : Evaluation) (p : LinearProgram)
    (m read : Machine) (b left : StepBudget) (dest id pc : U32) (operand : Operand)
    (site : Site) (point : LinearIndexExtract.eval.linear.SelectionSite)
    (items : OperandCall.value.Collection Value) (stack : alloc.vec.Vec (OperandCall.value.Collection Value))
    (atSite : instructionAt p m (.Outlined (.BeginIndex dest operand id)) site)
    (admitted : b.spend_step s.context = .ok (.Ok (), left))
    (advance : (m.pc + 1#u32 : Result U32) = .ok pc)
    (slot : selectionAt p id point)
    (readReceiver : Machine.read {m with pc} p operand = .ok (.List items, read))
    {operation : Str} (label : site.operation.text p = .ok operation)
    (push : alloc.vec.Vec.push read.index_receivers items = .ok stack) :
    run_next.answer s p m b = run_next.answer s p {read with index_receivers := stack} left := by
  apply run_continue s p m _ b left
  rw [step_beginIndex s p m b site dest id operand atSite]
  simp only [afterOutlined, admitted, advance,
    begin_list s p {m with pc} read site point dest id operand items stack slot readReceiver label push,
    Std.bind_ok, Std.uncurry_apply_pair]

theorem begin_fails (s : Evaluation) (p : LinearProgram)
    (m read : Machine) (b left : StepBudget) (dest id pc : U32) (operand : Operand)
    (site : Site) (point : LinearIndexExtract.eval.linear.SelectionSite)
    (receiver : Value) (failure : Failure)
    (atSite : instructionAt p m (.Outlined (.BeginIndex dest operand id)) site)
    (admitted : b.spend_step s.context = .ok (.Ok (), left))
    (advance : (m.pc + 1#u32 : Result U32) = .ok pc)
    (slot : selectionAt p id point)
    (readReceiver : Machine.read {m with pc} p operand = .ok (receiver, read))
    {operation : Str} (label : site.operation.text p = .ok operation)
    (rejected : LinearIndexExtract.eval.source_eval.filter_receiver point.receiver operation receiver = .ok (.Err failure)) :
    run_next.answer s p m b = .ok (.Err failure, s) := by
  apply run_stop s p m read b left
  rw [step_beginIndex s p m b site dest id operand atSite]
  simp only [afterOutlined, admitted, advance,
    begin_rejected s p {m with pc} read site point dest id operand receiver failure slot readReceiver label rejected,
    Std.bind_ok, Std.uncurry_apply_pair]

theorem receiver_rejected (text : PowerDiagnostics.Text)
    (s : Evaluation) (p : LinearProgram) (m read : Machine) (b left : StepBudget)
    (dest id pc : U32) (operand : Operand) (site : Site)
    (point : LinearIndexExtract.eval.linear.SelectionSite) (receiver : Value) (operation : Str)
    (atSite : instructionAt p m (.Outlined (.BeginIndex dest operand id)) site)
    (admitted : b.spend_step s.context = .ok (.Ok (), left))
    (advance : (m.pc + 1#u32 : Result U32) = .ok pc)
    (slot : selectionAt p id point)
    (readReceiver : Machine.read {m with pc} p operand = .ok (receiver, read))
    (label : site.operation.text p = .ok operation)
    (notNull : receiver ≠ .Null) (notList : ∀ xs, receiver ≠ .List xs) :
    run_next.answer s p m b = .ok (.Err (rejectedReceiver point operation), s) :=
  begin_fails s p m read b left dest id pc operand site point receiver _
    atSite admitted advance slot readReceiver label
    (IndexInstructions.receiver_rejected text point operation receiver notNull notList)

theorem initial_machine (p : LinearProgram) :
    ∃ m, Machine.new p (.new _) = .ok m ∧ m.pc = 0#u32 ∧ m.base = 0#usize ∧
      m.registers.val = List.replicate (UScalar.cast .Usize p.registers).val .Null ∧
      m.index_receivers = alloc.vec.Vec.new _ ∧ m.collections = alloc.vec.Vec.new _ := by
  have copied : LinearIndexExtract.value.Value.Insts.CoreCloneClone.clone .Null = .ok .Null := rfl
  obtain ⟨regs, made, contents, _⟩ := NumberInputs.checked (NumberInputs.filled
    LinearIndexExtract.value.Value.Insts.CoreCloneClone .Null (UScalar.cast .Usize p.registers) copied)
  simp only [Machine.new, lift, Std.bind_ok, made]
  exact ⟨_, rfl, rfl, rfl, contents, rfl, rfl⟩

def initialBudget (steps : Usize) : StepBudget := ⟨steps⟩

theorem initial_budget (steps : Usize) : StepBudget.new steps = .ok (initialBudget steps) := rfl

theorem admitted (s : Evaluation) (b : StepBudget) (positive : 0 < b.remaining.val)
    (active : EvaluationContext.is_cancelled s.context = .ok false) :
    ∃ left, b.spend_step s.context = .ok (.Ok (), left) ∧ left.remaining.val + 1 = b.remaining.val := by
  have sound := Usize.checked_sub_bv_spec b.remaining 1#usize
  cases sub : Usize.checked_sub b.remaining 1#usize with
  | none =>
    rw [sub] at sound
    scalar_tac
  | some rest =>
    rw [sub] at sound
    refine ⟨⟨rest⟩, ?_, by scalar_tac⟩
    simp only [StepBudget.spend_step, LinearIndexExtract.evaluation_context.EvaluationContext.is_cancelled,
      active, Std.bind_ok, sub, lift, Bool.false_eq_true, ↓reduceIte]

theorem guard_empty (s : Evaluation) (b : StepBudget)
    (active : EvaluationContext.is_cancelled s.context = .ok false)
    (closed : Usize.checked_sub b.remaining 1#usize = none) :
    b.spend_step s.context = .ok (.Err .Limit, b) := by
  simp only [StepBudget.spend_step, LinearIndexExtract.evaluation_context.EvaluationContext.is_cancelled,
    active, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, closed, lift]

theorem initial_guard (s : Evaluation) (steps left : Usize)
    (active : EvaluationContext.is_cancelled s.context = .ok false)
    (charged : Usize.checked_sub steps 1#usize = some left) :
    (initialBudget steps).spend_step s.context = .ok (.Ok (), ⟨left⟩) := by
  simp only [StepBudget.spend_step, LinearIndexExtract.evaluation_context.EvaluationContext.is_cancelled,
    active, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, initialBudget, charged, lift]

theorem receiver_missing (text : PowerDiagnostics.Text) (s : Evaluation) (p : LinearProgram)
    (steps : Usize) (site : Site) (dest slot nameId : U32) (label : Str)
    (first : ∀ m : Machine, m.pc = 0#u32 → instructionAt p m (.Input dest slot nameId) site)
    (active : EvaluationContext.is_cancelled s.context = .ok false)
    (lookup : (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (OperandCall.alloc.rcs.arc.Arc Str))
      p.names (UScalar.cast .Usize nameId) >>= OrderingEvaluation.readName) = .ok label)
    (absent : OrderingEvaluation.Reads s.input (UScalar.cast .Usize slot) none) :
    evaluate.answer s p steps = match Usize.checked_sub steps 1#usize with
      | some _ => .ok (.Err (.SemanticStop (OrderingEvaluation.missing site.span label)), s)
      | none => (do
        let failure ← step_refusal .Limit site p
        .ok (.Err failure, s)) := by
  obtain ⟨m, ready, pc, _, _, _, _⟩ := initial_machine p
  simp only [evaluate.answer_start, ready, initial_budget, Std.bind_ok]
  cases charged : Usize.checked_sub steps 1#usize with
  | some left =>
    have advance : (m.pc + 1#u32 : Result U32) = .ok 1#u32 := by rw [pc]; rfl
    exact host_missing text s p m (initialBudget steps) ⟨left⟩ site dest slot nameId 1#u32 label
      (first m pc) (initial_guard s steps left active charged) advance lookup absent
  | none =>
    have closed := guard_empty s (initialBudget steps) active charged
    rw [run_next.answer_next, step_input_refused s p m _ _ site dest slot nameId .Limit (first m pc) closed]
    simp [Std.bind_assoc, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

theorem entry_cancelled (s : Evaluation) (p : LinearProgram) (steps : Usize)
    (first : ∀ m : Machine, m.pc = 0#u32 →
      (∃ site dest slot nameId, instructionAt p m (.Input dest slot nameId) site) ∨
      (∃ site dest operand id, instructionAt p m (.Outlined (.BeginIndex dest operand id)) site))
    (cancelled : EvaluationContext.is_cancelled s.context = .ok true) :
    evaluate.answer s p steps = .ok (.Err (.Runtime .Cancelled), s) := by
  obtain ⟨m, ready, pc, _, _, _, _⟩ := initial_machine p
  have guard : (initialBudget steps).spend_step s.context = .ok (.Err .Cancelled, initialBudget steps) := by
    simp only [StepBudget.spend_step, LinearIndexExtract.evaluation_context.EvaluationContext.is_cancelled,
      cancelled, Std.bind_ok, ite_true]
  have refusal (site : Site) : step_refusal .Cancelled site p = .ok (.Runtime .Cancelled) := rfl
  simp only [evaluate.answer_start, ready, initial_budget, Std.bind_ok]
  rcases first m pc with ⟨site, dest, slot, nameId, atSite⟩ | ⟨site, dest, operand, id, atSite⟩
  · exact host_refused s p m (initialBudget steps) (initialBudget steps) site dest slot nameId .Cancelled
      (.Runtime .Cancelled) atSite guard (refusal site)
  · apply run_stop s p m m (initialBudget steps) (initialBudget steps)
    rw [step_beginIndex s p m (initialBudget steps) site dest id operand atSite]
    simp only [afterOutlined, guard, refusal, Std.bind_ok, Std.uncurry_apply_pair]

theorem read_item {T : Type} (v : alloc.vec.Vec T) (i : U32) (x : T)
    (found : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v (UScalar.cast .Usize i) = .ok x := by
  change Slice.index_usize v.slice (UScalar.cast .Usize i) = _
  rw [Slice.index_usize, Slice.getElem?_Usize_eq, U32.cast_Usize_val_eq]
  change (match v.val[i.val]? with
    | none => Result.fail .arrayOutOfBounds | some v => Result.ok v) = _
  rw [found]

abbrev oneReceiver (items : Collection Value) : alloc.vec.Vec (Collection Value) :=
  alloc.vec.Vec.from [items] (by simp; scalar_tac)

abbrev ReceiverPop : Prop :=
  ∀ items : Collection Value,
    StackExtract.alloc.vec.Vec.pop alloc.alloc.Global (oneReceiver items) =
      .ok (some items, alloc.vec.Vec.new _)

theorem zero_base (r : U32) :
    (0#usize + UScalar.cast .Usize r : Result Usize) = .ok (UScalar.cast .Usize r) := by
  obtain ⟨i, call, val⟩ := NumberInputs.checked
    (Usize.add_spec (x := 0#usize) (y := UScalar.cast .Usize r) (by scalar_tac))
  rw [call, show i = UScalar.cast .Usize r by apply UScalar.eq_of_val_eq; scalar_tac]

theorem write_and_finish (p : LinearProgram) (m : Machine) (pc : U32) (v : Value)
    (offset : (m.base + UScalar.cast .Usize 0#u32 : Result Usize) = .ok (UScalar.cast .Usize 0#u32))
    (room : (UScalar.cast .Usize 0#u32).val < m.registers.val.length)
    (atFinish : instructionAt p m (.Finish 0#u32) p.origin)
    (advance : (m.pc + 1#u32 : Result U32) = .ok pc) :
    ∃ written, m.write 0#u32 v = .ok written ∧ IndexRun.Finishes p written 0#u32 v := by
  let i := UScalar.cast .Usize 0#u32
  let written := {m with registers := m.registers.set i v}
  change i.val < m.registers.val.length at room
  refine ⟨written, IndexInstructions.write_temporary _ _ i _ offset room,
    p.origin, pc, {written with pc, registers := written.registers.set i .Null}, atFinish, advance, ?_⟩
  have valid : i.val < written.registers.val.length := by
    change i.val < (m.registers.set i v).length
    rwa [alloc.vec.Vec.set_length]
  have taken := IndexInstructions.take_temporary {written with pc} 0#u32 i offset valid
  have saved : written.registers.val[i.val] = v :=
    alloc.vec.Vec.getElem_set_eq _ m.registers i v valid
  rwa [saved] at taken

end
end Feelite.IndexRun
