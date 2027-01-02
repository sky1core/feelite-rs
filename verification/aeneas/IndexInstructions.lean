import LinearIndex
import NumberInputs
import PowerDiagnostics
import Batteries.Tactic.OpenPrivate

namespace Feelite.IndexInstructions

open Aeneas Aeneas.Std
abbrev Failure := feelite.eval.failure.EvaluationFailure
abbrev Outcome := fun T => core.result.Result T Failure
open OperandCall.value (Value)
open PowerBudgetExtract.eval.state (Evaluation)
open PowerBudgetExtract.evaluation_context (EvaluationContext)
open LinearIndexExtract.eval.linear (Instr SelectionSite LinearProgram Operand Operation Outlined Site)
open LinearIndexExtract.eval.source_eval (Machine Progress step step_outlined step_refusal)
open LinearIndexExtract.eval.state (StepBudget StepRefusal)
open private make from PowerDiagnostics

noncomputable section

def instructionAt (p : LinearProgram) (m : Machine) (instr : Instr) (site : Site) : Prop :=
  let ix := UScalar.cast .Usize m.pc
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Instr) p.code ix = .ok instr ∧
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Site) p.sites ix = .ok site

def selectionAt (p : LinearProgram) (id : U32) (point : SelectionSite) : Prop :=
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice SelectionSite)
    p.indexes (UScalar.cast .Usize id) = .ok point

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
    let (r, next, updated) ← step_outlined s p {m with pc} site instr
    match r with
    | .Ok () => .ok (.Ok .Continue, next, updated, budget)
    | .Err failure => .ok (.Err failure, next, updated, budget)

theorem step_beginIndex (s : Evaluation) (p : LinearProgram)
    (m : Machine) (b : StepBudget) (site : Site) (dest id : U32) (operand : Operand)
    (atSite : instructionAt p m (.Outlined (.BeginIndex dest operand id)) site) :
    step s p m b = afterOutlined s m b p site (.BeginIndex dest operand id) := by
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
    rcases output with ⟨outcome, next, updated⟩
    cases outcome with
    | Ok u =>
      cases u
      simp [core.result.Result.Insts.CoreOpsTry.branch]
    | Err failure =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

theorem step_index (s : Evaluation) (p : LinearProgram)
    (m : Machine) (b : StepBudget) (site : Site) (dest id : U32) (operand : Operand)
    (atSite : instructionAt p m (.Outlined (.Index dest operand id)) site) :
    step s p m b = afterOutlined s m b p site (.Index dest operand id) := by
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
    rcases output with ⟨outcome, next, updated⟩
    cases outcome with
    | Ok u =>
      cases u
      simp [core.result.Result.Insts.CoreOpsTry.branch]
    | Err failure =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]

open OperandCall.value (Collection)

theorem begin_null (s : Evaluation) (p : LinearProgram) (m read written : Machine)
    (site : Site) (point : SelectionSite) (dest id : U32) (operand : Operand)
    (slot : selectionAt p id point)
    (readReceiver : m.read p operand = .ok (.Null, read))
    {operation : Str} (label : site.operation.text p = .ok operation)
    (write : read.write dest .Null = .ok written) :
    step_outlined s p m site (.BeginIndex dest operand id) =
      .ok (.Ok (), s, {written with pc := point.done}) := by
  unfold selectionAt at slot
  simp only [step_outlined, lift, slot, readReceiver, label,
    LinearIndexExtract.eval.source_eval.filter_receiver, write, Std.bind_ok,
    Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]

theorem begin_list (s : Evaluation) (p : LinearProgram) (m read : Machine)
    (site : Site) (point : SelectionSite) (dest id : U32) (operand : Operand)
    (items : Collection Value) (stack : alloc.vec.Vec (Collection Value))
    (slot : selectionAt p id point)
    (readReceiver : m.read p operand = .ok (.List items, read))
    {operation : Str} (label : site.operation.text p = .ok operation)
    (push : alloc.vec.Vec.push read.index_receivers items = .ok stack) :
    step_outlined s p m site (.BeginIndex dest operand id) =
      .ok (.Ok (), s, {read with index_receivers := stack}) := by
  unfold selectionAt at slot
  simp only [step_outlined, lift, slot, readReceiver, label,
    LinearIndexExtract.eval.source_eval.filter_receiver, push, Std.bind_ok,
    Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch]

def rejectedReceiver (point : SelectionSite) (operation : Str) : Failure :=
  .SubsetStop ⟨point.receiver, .Borrowed (toStr "SUBSET_UNSUPPORTED"), operation,
    toStr "filtering requires a list receiver", none, toStr ""⟩

theorem receiver_rejected (text : PowerDiagnostics.Text) (point : SelectionSite) (operation : Str)
    (receiver : Value)
    (nonNull : receiver ≠ .Null) (nonList : ∀ xs, receiver ≠ .List xs) :
    LinearIndexExtract.eval.source_eval.filter_receiver point.receiver operation receiver =
      .ok (.Err (rejectedReceiver point operation)) := by
  cases receiver with
  | Null => exact False.elim (nonNull rfl)
  | List xs => exact False.elim (nonList xs rfl)
  | _ =>
    simp only [LinearIndexExtract.eval.source_eval.filter_receiver,
      LinearIndexExtract.eval.failure.subset_stop, LinearIndexExtract.diagnostic.Diagnostic.new, make text,
      feelite.diagnostic.Diagnostic.at_operation, core.convert.IntoFrom.into, text.2.1,
      Std.bind_ok, rejectedReceiver]

theorem begin_rejected (s : Evaluation) (p : LinearProgram) (m read : Machine)
    (site : Site) (point : SelectionSite) (dest id : U32) (operand : Operand)
    (receiver : Value) (failure : Failure) (slot : selectionAt p id point)
    (readReceiver : m.read p operand = .ok (receiver, read))
    {operation : Str} (label : site.operation.text p = .ok operation)
    (rejected : LinearIndexExtract.eval.source_eval.filter_receiver point.receiver operation receiver = .ok (.Err failure)) :
    step_outlined s p m site (.BeginIndex dest operand id) = .ok (.Err failure, s, read) := by
  unfold selectionAt at slot
  simp only [step_outlined, lift, slot, readReceiver, label, rejected, Std.bind_ok, Std.uncurry_apply_pair,
    core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok]

theorem index_operand (s : Evaluation) (p : LinearProgram) (m read : Machine)
    (site : Site) (point : SelectionSite) (dest id : U32) (operand : Operand)
    (selector : Value) (operation : Str) (items : Collection Value) (stack : alloc.vec.Vec (Collection Value))
    (slot : selectionAt p id point)
    (pop : StackExtract.alloc.vec.Vec.pop alloc.alloc.Global m.index_receivers = .ok (some items, stack))
    (readSelector : Machine.read {m with index_receivers := stack} p operand = .ok (selector, read))
    (label : site.operation.text p = .ok operation) :
    step_outlined s p m site (.Index dest operand id) = (do
      let result ← LinearIndexExtract.eval.source_eval.finish_filter_index point.selector operation items selector
      match result with
      | .Err failure => .ok (.Err failure, s, read)
      | .Ok selected => do
        let updated ← read.write dest selected
        .ok (.Ok (), s, updated)) := by
  unfold selectionAt at slot
  simp only [step_outlined, lift, slot, pop, readSelector, label, Std.bind_ok, Std.uncurry_apply_pair,
    core.option.Option.expect, Result.ofOption]
  congr 1
  funext result
  cases result <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

theorem step_copy (s : Evaluation) (p : LinearProgram)
    (m read written : Machine) (budget left : StepBudget)
    (site : Site) (dest pc : U32) (operand : Operand) (v : Value)
    (atSite : instructionAt p m (.Copy dest operand) site)
    (admitted : budget.spend_step s.context = .ok (.Ok (), left))
    (advance : (m.pc + 1#u32 : Result U32) = .ok pc)
    (loaded : Machine.read {m with pc} p operand = .ok (v, read))
    (saved : read.write dest v = .ok written) :
    step s p m budget = .ok (.Ok .Continue, s, written, left) := by
  obtain ⟨instr, location⟩ := atSite
  simp only [step, lift, instr, location, admitted, advance, loaded, saved, Std.bind_ok, Std.uncurry_apply_pair]

theorem step_input (s : Evaluation) (p : LinearProgram) (m : Machine)
    (b budget : StepBudget) (site : Site) (dest slot nameId pc : U32) (label : Str)
    (atSite : instructionAt p m (.Input dest slot nameId) site)
    (admitted : b.spend_step s.context = .ok (.Ok (), budget))
    (advance : (m.pc + 1#u32 : Result U32) = .ok pc)
    (lookup : (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (OperandCall.alloc.rcs.arc.Arc Str))
      p.names (UScalar.cast .Usize nameId) >>= fun a =>
      OutcomeCall.alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global a) = .ok label) :
    step s p m b = (do
      let loaded ← StackExtract.eval.eval_host s site.span (UScalar.cast .Usize slot) label
      match loaded with
      | .Ok v => do
        let updated ← Machine.write {m with pc} dest v
        .ok (.Ok .Continue, s, updated, budget)
      | .Err failure => .ok (.Err failure, s, {m with pc}, budget)) := by
  obtain ⟨instr, location⟩ := atSite
  simp only [step, lift, Std.bind_ok, instr, location, admitted, advance, Std.uncurry_apply_pair]
  change Std.bind _ _ = _ at lookup
  rw [← Std.bind_assoc, lookup, Std.bind_ok]
  congr 1
  funext loaded
  cases loaded <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

theorem step_input_refused (s : Evaluation) (p : LinearProgram) (m : Machine)
    (b budget : StepBudget) (site : Site) (dest slot nameId : U32) (refusal : StepRefusal)
    (atSite : instructionAt p m (.Input dest slot nameId) site)
    (closed : b.spend_step s.context = .ok (.Err refusal, budget)) :
    step s p m b = (do
      let f ← step_refusal refusal site p
      .ok (.Err f, s, m, budget)) := by
  obtain ⟨instr, location⟩ := atSite
  simp only [step, lift, Std.bind_ok, instr, location, closed, Std.uncurry_apply_pair]

theorem step_finish (s : Evaluation) (p : LinearProgram) (m : Machine)
    (b : StepBudget) (site : Site) (dest pc : U32) (atSite : instructionAt p m (.Finish dest) site)
    (advance : (m.pc + 1#u32 : Result U32) = .ok pc) :
    step s p m b = .ok (.Ok (.Finish dest), s, {m with pc}, b) := by
  obtain ⟨instr, location⟩ := atSite
  simp only [step, lift, Std.bind_ok, instr, location, advance]

open StackExtract.iteration.iteration_output (Size)

theorem step_begin_collection (s : Evaluation) (p : LinearProgram) (m : Machine)
    (b left : StepBudget) (site : Site) (pc : U32) (size : Size) (sizes : alloc.vec.Vec Size)
    (atSite : instructionAt p m .BeginCollection site)
    (admitted : b.spend_step s.context = .ok (.Ok (), left))
    (advance : (m.pc + 1#u32 : Result U32) = .ok pc)
    (start : LinearIndexExtract.iteration.iteration_output.Size.new = .ok size) (push : alloc.vec.Vec.push m.collections size = .ok sizes) :
    step s p m b = .ok (.Ok .Continue, s, {m with pc, collections := sizes}, left) := by
  obtain ⟨instr, location⟩ := atSite
  simp only [step, lift, instr, location, admitted, advance, start, push,
    Std.bind_ok, Std.uncurry_apply_pair]

theorem step_check_item (s : Evaluation) (p : LinearProgram) (m : Machine)
    (b left : StepBudget) (site : Site) (reg pc : U32) (ix : Usize) (v : Value)
    (size next : Size) (sizes : Slice Size) (put : Slice Size → alloc.vec.Vec Size)
    (set : Option Size → Slice Size) (checked : core.result.Result Unit StackExtract.value.DepthLimit)
    (atSite : instructionAt p m (.CheckItem reg) site)
    (admitted : b.spend_step s.context = .ok (.Ok (), left))
    (advance : (m.pc + 1#u32 : Result U32) = .ok pc)
    (offset : (m.base + UScalar.cast .Usize reg : Result Usize) = .ok ix)
    (item : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Value) m.registers ix = .ok v)
    (borrowed : alloc.vec.Vec.deref_mut m.collections = (sizes, put))
    (last : LinearIndexExtract.core.slice.Slice.last_mut sizes = .ok (some size, set))
    (room : Size.check_value size v = .ok (checked, next)) :
    step s p m b = (do
      let updated := {m with pc, collections := put (set (some next))}
      match checked with
      | .Ok () => .ok (.Ok .Continue, s, updated, left)
      | .Err _ => do
        let failure ← LinearIndexExtract.eval.collection_depth_limit site.span (toStr "[")
        .ok (.Err failure, s, updated, left)) := by
  obtain ⟨instr, location⟩ := atSite
  simp only [step, lift, instr, location, admitted, advance, offset, item, borrowed, last, room,
    Std.bind_ok, Std.uncurry_apply_pair]
  cases checked <;>
    simp [LinearIndexExtract.core.result.Result.is_err, feelite.core.result.Result.is_err, read_discriminant]

theorem step_list (s next : Evaluation) (p : LinearProgram) (m taken : Machine)
    (b left : StepBudget) (site : Site) (dest first count pc : U32) (result : Outcome Value)
    (atSite : instructionAt p m (.List dest first count) site)
    (admitted : b.spend_step s.context = .ok (.Ok (), left))
    (advance : (m.pc + 1#u32 : Result U32) = .ok pc)
    (assembled : Machine.take_list {m with pc} s site.span first count = .ok (result, taken, next)) :
    step s p m b = (do
      match result with
      | .Ok list =>
        let written ← taken.write dest list
        .ok (.Ok .Continue, next, written, left)
      | .Err failure => .ok (.Err failure, next, taken, left)) := by
  obtain ⟨instr, location⟩ := atSite
  simp only [step, lift, instr, location, admitted, advance, assembled, Std.bind_ok, Std.uncurry_apply_pair]
  cases result <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

theorem write_temporary (m : Machine) (r : U32) (index : Usize) (v : Value)
    (offset : (m.base + UScalar.cast .Usize r : Result Usize) = .ok index)
    (valid : index.val < m.registers.length) :
    m.write r v = .ok {m with registers := m.registers.set index v} := by
  obtain ⟨entry, access, eq⟩ := NumberInputs.checked
    (alloc.vec.Vec.index_mut_usize_spec m.registers index valid)
  rcases entry with ⟨old, put⟩
  simp only [Machine.write, lift, offset, alloc.vec.Vec.index_mut_slice_index, access, eq.2,
    Std.bind_ok, Std.uncurry_apply_pair]

theorem take_temporary (m : Machine) (r : U32) (index : Usize)
    (offset : (m.base + UScalar.cast .Usize r : Result Usize) = .ok index)
    (valid : index.val < m.registers.val.length) :
    m.take_temp r = .ok (m.registers.val[index.val], {m with registers := m.registers.set index .Null}) := by
  obtain ⟨entry, access, eq⟩ := NumberInputs.checked
    (alloc.vec.Vec.index_mut_usize_spec m.registers index (by simpa using valid))
  rcases entry with ⟨old, put⟩
  simp only [Machine.take_temp, lift, offset, alloc.vec.Vec.index_mut_slice_index, access, eq.2,
    Std.bind_ok, Std.uncurry_apply_pair, core.mem.replace, eq.1]

theorem read_literal (m : Machine) (p : LinearProgram) (index : U32) (value : Value)
    (entry : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Value)
      p.constants (UScalar.cast .Usize index) = .ok value)
    (copied : LinearIndexExtract.value.Value.Insts.CoreCloneClone.clone value = .ok value) :
    m.read p (.Constant index) = .ok (value, m) := by
  simp only [Machine.read, lift, entry, copied, Std.bind_ok]

end
end Feelite.IndexInstructions
