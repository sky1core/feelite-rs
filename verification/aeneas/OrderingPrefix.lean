import OrderingLowering
import OrderingLoop
import NumberInputs
import Batteries.Tactic.OpenPrivate

namespace Feelite.OrderingEvaluation

open Aeneas Aeneas.Std
open BoundarySpec (Number Span Outcome)
open BinaryExtract.eval (operate_binary)
open OperandCall.syntax.ast (Op)
open OperandCall.value (Value)
open OutcomeCall.syntax.ast (Expr)
open LinearOrderingExtract.eval.linear (Instr LinearProgram Site)
open LinearOrderingExtract.eval.source_eval (Machine evaluate run_next step_refusal)
open LinearOrderingExtract.eval.state (StepBudget)
open PowerBudgetExtract (Poll)
open PowerBudgetExtract.evaluation_context (EvaluationContext)
open feelite.diagnostic (Diagnostic)
open private make from PowerDiagnostics
open PowerBudgetExtract.eval.state (Evaluation)

noncomputable section

private theorem index_zero {T : Type} (x : T) (xs : List T) (bound : (x :: xs).length ≤ Usize.max) :
    readIndex (alloc.vec.Vec.from (x :: xs) bound) 0#u32 = .ok x := by
  have zero : (UScalar.cast .Usize 0#u32).val = 0 := by
    rw [U32.cast_Usize_val_eq]
    scalar_tac
  change Slice.index_usize (alloc.vec.Vec.from (x :: xs) bound).slice (UScalar.cast .Usize 0#u32) = _
  rw [Slice.index_usize, Slice.getElem?_Usize_eq]
  change (match (alloc.vec.Vec.from (x :: xs) bound).val[(UScalar.cast .Usize 0#u32).val]? with
    | none => Result.fail .arrayOutOfBounds | some v => Result.ok v) = _
  rw [alloc.vec.Vec.from_val, zero]
  rfl

private theorem initial_machine (p : LinearProgram) :
    ∃ m, Machine.new p (.new _) = .ok m ∧ m.pc = 0#u32 ∧ m.base = 0#usize ∧
      m.registers.val.length = (UScalar.cast .Usize p.registers).val := by
  have copied : LinearOrderingExtract.value.Value.Insts.CoreCloneClone.clone .Null = .ok .Null := rfl
  obtain ⟨regs, made, values, _⟩ := NumberInputs.checked (NumberInputs.filled
    LinearOrderingExtract.value.Value.Insts.CoreCloneClone .Null (UScalar.cast .Usize p.registers) copied)
  unfold Machine.new
  simp only [lift, Std.bind_ok, made]
  exact ⟨_, rfl, rfl, rfl, by rw [values, List.length_replicate]⟩

theorem initial_budget (steps : Usize) : StepBudget.new steps = .ok ⟨steps⟩ := rfl

theorem budget_debit (n left : Usize) (count : left.val + 1 = n.val) :
    Usize.checked_sub n 1#usize = some left := by
  have sound := Usize.checked_sub_bv_spec n 1#usize
  cases used : Usize.checked_sub n 1#usize with
  | none =>
    rw [used] at sound
    exfalso
    scalar_tac
  | some actual =>
    rw [used] at sound
    congr 1
    apply UScalar.eq_of_val_eq
    have val := sound.2.1
    scalar_tac

def limitDiagnostic (span : Span) (op : Str) : Diagnostic :=
  ⟨span, .Borrowed (toStr "RESOURCE_LIMIT"), op,
    toStr "evaluated expression limit exceeded", none, toStr ""⟩

theorem guard_limit {poll : Poll} {ctx : EvaluationContext} {b : StepBudget}
    (text : PowerDiagnostics.Text) (site : Site) (p : LinearProgram) (op : Str)
    (spelling : site.operation.text p = .ok op)
    (active : poll ctx = .ok false) (spent : b.remaining.checked_sub 1#usize = none) :
    checked poll b ctx site p = .ok (.Err (.Failure (limitDiagnostic site.span op)), b) := by
  have refusal : step_refusal .Limit site p = .ok (.Failure (limitDiagnostic site.span op)) := by
    simp only [step_refusal, make text, spelling, feelite.diagnostic.Diagnostic.at_operation,
      core.convert.IntoFrom.into, text.2.1, Std.bind_ok, limitDiagnostic]
    rfl
  simp only [checked, StepBudget.spend_step.observed, active, Std.bind_ok, Std.uncurry_apply_pair,
    Bool.false_eq_true, ↓reduceIte, spent, lift, refusal]

def firstLimit (root lhs rhs : Span) (op : Str) : OperandShape → OperandShape → Diagnostic
  | .input _ _, _ => limitDiagnostic lhs (toStr "evaluate")
  | _, .input _ _ => limitDiagnostic rhs (toStr "evaluate")
  | _, _ => limitDiagnostic root op

private theorem first_instruction (root lhs rhs : Span) (op : Op) (spelling : Str)
    (left right : OperandShape) (m : Machine) (pc : m.pc = 0#u32) :
    let p := orderedProgram root lhs rhs op spelling left right
    (∃ dst slot key span opName, Loaded p m (.Input dst slot key) ⟨span, .Static opName⟩ ∧
      firstLimit root lhs rhs spelling left right = limitDiagnostic span opName) ∨
    (Loaded p m (.Binary op 0#u32 (.Constant 0#u32) (.Constant 1#u32)) ⟨root, .Static spelling⟩ ∧
      firstLimit root lhs rhs spelling left right = limitDiagnostic root spelling) := by
  cases left <;> cases right <;>
    simp only [orderedProgram, Loaded, pc, OperandShape.code, OperandShape.sites,
      List.nil_append, List.cons_append, index_zero, firstLimit] <;>
    first
    | exact Or.inl ⟨_, _, _, _, _, ⟨rfl, rfl⟩, rfl⟩
    | exact Or.inr (by simp [OperandShape.operand, OperandShape.constants])

theorem ordered_initial_cancelled (s : Evaluation) (poll : U32 → Poll) (steps : Usize)
    (root lhs rhs : Span) (op : Op) (spelling : Str) (left right : OperandShape)
    (stop : poll 0#u32 s.context = .ok true) :
    evaluate.answer.observed poll s (orderedProgram root lhs rhs op spelling left right) steps =
      .ok (.Err (.Runtime .Cancelled), s) := by
  let p := orderedProgram root lhs rhs op spelling left right
  obtain ⟨m, made, pc, _, _⟩ := initial_machine p
  apply start_run made (initial_budget steps)
  have stopAt : poll m.pc s.context = .ok true := pc ▸ stop
  rcases first_instruction root lhs rhs op spelling left right m pc with
    ⟨dest, slot, key, span, opName, input, _⟩ | ⟨binary, _⟩
  · exact input_cancelled input stopAt
  · exact binary_cancelled binary stopAt

theorem ordered_initial_exhausted (s : Evaluation) (poll : U32 → Poll) (steps : Usize)
    (root lhs rhs : Span) (op : Op) (spelling : Str) (left right : OperandShape)
    (active : poll 0#u32 s.context = .ok false) (spent : steps.checked_sub 1#usize = none)
    (text : PowerDiagnostics.Text) :
    evaluate.answer.observed poll s (orderedProgram root lhs rhs op spelling left right) steps =
      .ok (.Err (.Failure (firstLimit root lhs rhs spelling left right)), s) := by
  let p := orderedProgram root lhs rhs op spelling left right
  obtain ⟨m, made, pc, _, _⟩ := initial_machine p
  apply start_run made (initial_budget steps)
  have activeAt : poll m.pc s.context = .ok false := pc ▸ active
  rcases first_instruction root lhs rhs op spelling left right m pc with
    ⟨dest, slot, key, span, opName, input, report⟩ | ⟨binary, report⟩
  · rw [report]
    exact input_refused input (guard_limit text _ _ opName rfl activeAt spent)
  · rw [report]
    exact binary_refused binary (guard_limit text _ _ spelling rfl activeAt spent)

theorem initial_input_missing (s : Evaluation) (poll : U32 → Poll)
    (steps after : Usize) (paid : steps.checked_sub 1#usize = some after)
    (p : LinearProgram) (site : Site) (dest slot keyIndex : U32) (key : Key) (nameText : Str)
    (code : readIndex p.code 0#u32 = .ok (.Input dest slot keyIndex))
    (atSite : readIndex p.sites 0#u32 = .ok site)
    (keyAt : readIndex p.names keyIndex = .ok key)
    (active : poll 0#u32 s.context = .ok false) (named : readName key = .ok nameText)
    (absent : Reads s.input (UScalar.cast .Usize slot) none)
    (text : PowerDiagnostics.Text) :
    evaluate.answer.observed poll s p steps = .ok (.Err (.SemanticStop (missing site.span nameText)), s) := by
  obtain ⟨m, made, pc, _, _⟩ := initial_machine p
  apply start_run made (initial_budget steps)
  have input : Loaded p m (.Input dest slot keyIndex) site := ⟨pc ▸ code, pc ▸ atSite⟩
  have advance : (m.pc + 1#u32 : Result U32) = .ok 1#u32 := by rw [pc]; rfl
  exact input_failed input (guard_active site p (pc ▸ active) paid)
    advance keyAt named absent text

theorem initial_input_exhausted (s : Evaluation) (poll : U32 → Poll) (steps : Usize)
    (p : LinearProgram) (site : Site) (dest slot key : U32)
    (code : readIndex p.code 0#u32 = .ok (.Input dest slot key))
    (atSite : readIndex p.sites 0#u32 = .ok site)
    (active : poll 0#u32 s.context = .ok false) (spent : steps.checked_sub 1#usize = none)
    (text : PowerDiagnostics.Text) :
    evaluate.answer.observed poll s p steps =
      Std.bind (site.operation.text p) (fun op => .ok (.Err (.Failure (limitDiagnostic site.span op)), s)) := by
  obtain ⟨m, made, pc, _, _⟩ := initial_machine p
  rw [start_run_result made (initial_budget steps)]
  have input : Loaded p m (.Input dest slot key) site := ⟨pc ▸ code, pc ▸ atSite⟩
  have go : poll m.pc s.context = .ok false := pc ▸ active
  cases site with
  | mk span operation =>
    cases operation with
    | Static op =>
      simp only [LinearOrderingExtract.eval.linear.Operation.text, Std.bind_ok]
      exact input_refused input (guard_limit text _ p op rfl go spent)
    | Name index =>
      rw [run_next.answer.observed_next, step_input input]
      simp only [checked, StepBudget.spend_step.observed, go, Std.bind_ok, Std.uncurry_apply_pair,
        Bool.false_eq_true, ↓reduceIte, spent, lift, step_refusal, make text,
        LinearOrderingExtract.eval.linear.Operation.text, Aeneas.Std.bind_fail]

theorem ordered_left_missing (s : Evaluation) (poll : U32 → Poll)
    (steps after : Usize) (paid : steps.checked_sub 1#usize = some after)
    (root lhs rhs : Span) (op : Op) (spelling : Str)
    (slot : Usize) (key : Key) (keyText : Str) (right : OperandShape)
    (active : poll 0#u32 s.context = .ok false) (named : readName key = .ok keyText)
    (absent : Reads s.input (UScalar.cast .Usize (UScalar.cast .U32 slot)) none)
    (text : PowerDiagnostics.Text) :
    evaluate.answer.observed poll s (orderedProgram root lhs rhs op spelling (.input slot key) right) steps =
      .ok (.Err (.SemanticStop (missing lhs keyText)), s) :=
  initial_input_missing s poll steps after paid _ ⟨lhs, .Static (toStr "evaluate")⟩ 1#u32 _ 0#u32 key keyText
    (index_zero _ _ _) (index_zero _ _ _) (index_zero _ _ _) active named absent text

theorem ordered_first_right_missing (s : Evaluation) (poll : U32 → Poll)
    (steps after : Usize) (paid : steps.checked_sub 1#usize = some after)
    (root lhs rhs : Span) (op : Op) (spelling : Str)
    (left : OperandShape) (literal : left.names = []) (slot : Usize) (key : Key) (keyText : Str)
    (active : poll 0#u32 s.context = .ok false) (named : readName key = .ok keyText)
    (absent : Reads s.input (UScalar.cast .Usize (UScalar.cast .U32 slot)) none)
    (text : PowerDiagnostics.Text) :
    evaluate.answer.observed poll s (orderedProgram root lhs rhs op spelling left (.input slot key)) steps =
      .ok (.Err (.SemanticStop (missing rhs keyText)), s) := by
  cases left with
  | input j k => simp [OperandShape.names] at literal
  | number | null | boolean =>
    exact initial_input_missing s poll steps after paid _ ⟨rhs, .Static (toStr "evaluate")⟩ 1#u32 _ 0#u32 key keyText
      (index_zero _ _ _) (index_zero _ _ _) (index_zero _ _ _) active named absent text

private def machineAt (pc : U32) (first second : Value) : Machine :=
  { registers := alloc.vec.Vec.from [first, second] (by simp; scalar_tac)
    base := 0#usize
    pc
    returns := alloc.vec.Vec.new _
    iterations := alloc.vec.Vec.new _
    filters := alloc.vec.Vec.new _
    index_receivers := alloc.vec.Vec.new _
    collections := alloc.vec.Vec.new _ }

private theorem initial_two (p : LinearProgram) (count : p.registers = 2#u32) :
    Machine.new p (.new _) = .ok (machineAt 0#u32 .Null .Null) := by
  have width : UScalar.cast .Usize 2#u32 = 2#usize := by
    apply UScalar.eq_of_val_eq
    rw [U32.cast_Usize_val_eq]
    scalar_tac
  have copied : LinearOrderingExtract.value.Value.Insts.CoreCloneClone.clone .Null = .ok .Null := rfl
  obtain ⟨regs, made, values, _⟩ := NumberInputs.checked (NumberInputs.filled
    LinearOrderingExtract.value.Value.Insts.CoreCloneClone .Null 2#usize copied)
  have same : regs = (machineAt 0#u32 .Null .Null).registers := by
    apply alloc.vec.Vec.ext
    rw [values]
    change List.replicate (2#usize).val Value.Null = (alloc.vec.Vec.from [Value.Null, .Null] _).val
    rw [alloc.vec.Vec.from_val, show (2#usize).val = 2 by scalar_tac]
    rfl
  simp only [Machine.new, count, width, lift, Std.bind_ok, made, same]
  rfl

private theorem index_one {T : Type} (a z : T) (xs : List T) (bound : (a :: z :: xs).length ≤ Usize.max) :
    readIndex (alloc.vec.Vec.from (a :: z :: xs) bound) 1#u32 = .ok z := by
  have one : (UScalar.cast .Usize 1#u32).val = 1 := by
    rw [U32.cast_Usize_val_eq]
    scalar_tac
  change Slice.index_usize (alloc.vec.Vec.from (a :: z :: xs) bound).slice (UScalar.cast .Usize 1#u32) = _
  rw [Slice.index_usize, Slice.getElem?_Usize_eq]
  change (match (alloc.vec.Vec.from (a :: z :: xs) bound).val[(UScalar.cast .Usize 1#u32).val]? with
    | none => Result.fail .arrayOutOfBounds | some v => Result.ok v) = _
  rw [alloc.vec.Vec.from_val, one]
  rfl

theorem read_constant (p : LinearProgram) (m : Machine) (reg : U32) (value : Value)
    (access : readIndex p.constants reg = .ok value)
    (copied : StackExtract.value.Value.Insts.CoreCloneClone.clone value = .ok value) :
    Machine.read m p (.Constant reg) = .ok (value, m) := by
  have same : LinearOrderingExtract.value.Value.Insts.CoreCloneClone.clone value = .ok value := copied
  unfold readIndex at access
  simp only [Machine.read, lift, access, Std.bind_ok, same]

theorem read_constant_run (p : LinearProgram) (m : Machine) (reg : U32)
    (v : Value) (access : readIndex p.constants reg = .ok v)
    (copied : RestatementView.Run (ValueCopyReturns v) (cloneValue v) (· = v)) :
    RestatementView.Run (ValueCopyReturns v) (Machine.read m p (.Constant reg)) (· = (v, m)) := by
  unfold readIndex at access
  simp only [Machine.read, lift, access, Std.bind_ok]
  exact run_returns (run_bind copied (run_of_eq (returns := True) rfl))
    (fun h => ⟨h, trivial⟩)

private theorem index_mut_first (a z : Value) (bound : [a, z].length ≤ Usize.max) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Value)
      (alloc.vec.Vec.from [a, z] bound) 0#usize =
      .ok (a, fun v => alloc.vec.Vec.from [v, z] bound) := by
  have cast : UScalar.cast .Usize 0#u32 = 0#usize := by
    apply UScalar.eq_of_val_eq
    rw [U32.cast_Usize_val_eq]
    scalar_tac
  have found : Slice.index_usize (alloc.vec.Vec.from [a, z] bound).slice 0#usize = .ok a := by
    change alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Value)
      (alloc.vec.Vec.from [a, z] bound) 0#usize = _
    simpa only [readIndex, cast] using index_zero a [z] bound
  simp only [alloc.vec.Vec.index_mut, Slice.index_mut_usize, found, bind_tc_ok, pure_tc_eq,
    Slice.set, show (0#usize).val = 0 by scalar_tac, Slice.setAtNat]
  rfl

private theorem write_temporary (m : Machine) (value : Value) (reg : U32)
    (base : m.base = 0#usize) (fits : reg.val < m.registers.val.length) :
    ∃ next, Machine.write m reg value = .ok next ∧
      next.pc = m.pc ∧ next.base = m.base ∧ next.registers.val.length = m.registers.val.length := by
  let index := UScalar.cast .Usize reg
  have indexValue : index.val = reg.val := U32.cast_Usize_val_eq reg
  have fitsIndex : index.val < m.registers.slice.length := by
    change index.val < m.registers.val.length
    omega
  have offset : (m.base + index : Result Usize) = .ok index := by
    rw [base]
    obtain ⟨r, result, val⟩ := NumberInputs.checked
      (Usize.add_spec (x := 0#usize) (y := index) (by scalar_tac))
    rw [result, show r = index by apply UScalar.eq_of_val_eq; scalar_tac]
  obtain ⟨entry, sliceAt, properties⟩ := NumberInputs.checked
    (Slice.index_mut_usize_spec m.registers.slice index fitsIndex)
  have update : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Value)
      m.registers index = .ok (entry.1, fun v => ⟨m.registers.slice.set index v⟩) := by
    rcases entry with ⟨old, back⟩
    simp only [alloc.vec.Vec.index_mut, sliceAt, properties.2, bind_tc_ok, pure_tc_eq]
  refine ⟨{ m with registers := ⟨m.registers.slice.set index value⟩ }, ?_, rfl, rfl, ?_⟩
  · dsimp only [index] at offset update
    simp only [Machine.write, lift, Std.bind_ok, Std.uncurry_apply_pair, offset, update]
    rfl
  · change (m.registers.slice.set index value).val.length = m.registers.slice.val.length
    rw [Slice.set_val_eq, List.length_set]

private theorem left_loaded (share : SharedCopy)
    (s : Evaluation) (poll : U32 → Poll)
    (steps afterFirst : Usize) (paid : steps.checked_sub 1#usize = some afterFirst)
    (root lhs rhs : Span) (op : Op) (spelling : Str) (right : OperandShape)
    (slot : Usize) (key : Key) (keyText : Str) (value : Value)
    (active : poll 0#u32 s.context = .ok false) (named : readName key = .ok keyText)
    (bound : Reads s.input (UScalar.cast .Usize (UScalar.cast .U32 slot)) (some value))
    (content : ValueCopyContent value) :
    let p := orderedProgram root lhs rhs op spelling (.input slot key) right
    ∃ m, m.pc = 1#u32 ∧ m.base = 0#usize ∧ m.registers.val.length = 3 ∧
      ∀ {returns : Prop} {post : Outcome Value × Evaluation → Prop},
        RestatementView.Run returns (run_next.answer.observed poll s p m ⟨afterFirst⟩) post →
        RestatementView.Run (ValueCopyReturns value ∧ returns) (evaluate.answer.observed poll s p steps) post := by
  let p := orderedProgram root lhs rhs op spelling (.input slot key) right
  let site : Site := ⟨lhs, .Static (toStr "evaluate")⟩
  obtain ⟨m, made, pc, base, size⟩ := initial_machine p
  have size3 : m.registers.val.length = 3 := by
    rw [size, U32.cast_Usize_val_eq]
    change (3#u32).val = 3
    scalar_tac
  have activeAt : poll m.pc s.context = .ok false := pc ▸ active
  have input : Loaded p m (.Input 1#u32 (UScalar.cast .U32 slot) 0#u32) site := by
    simp only [p, site, orderedProgram, Loaded, pc, OperandShape.code, OperandShape.sites,
      List.cons_append, index_zero, and_self]
  have keyAt : readIndex p.names 0#u32 = .ok key := by
    simp only [p, orderedProgram, OperandShape.names, List.cons_append, index_zero]
  have advance : (m.pc + 1#u32 : Result U32) = .ok 1#u32 := by rw [pc]; rfl
  obtain ⟨loaded, write, atOne, atBase, length⟩ :=
    write_temporary { m with pc := 1#u32 } value 1#u32 base (by scalar_tac)
  refine ⟨loaded, atOne, atBase.trans base, length.trans size3, ?_⟩
  intro returns post run
  rw [start_run_result made (initial_budget steps)]
  exact input_continues input
    (guard_active site p activeAt paid)
    advance keyAt named bound (value_copy share value content) write run

theorem ordered_right_lookup (share : SharedCopy)
    (s : Evaluation) (poll : U32 → Poll)
    (steps afterFirst : Usize) (paid : steps.checked_sub 1#usize = some afterFirst)
    (root lhs rhs : Span) (op : Op) (spelling : Str)
    (leftSlot rightSlot : Usize) (leftKey rightKey : Key) (leftText rightText : Str) (value : Value)
    (active : poll 0#u32 s.context = .ok false) (namedLeft : readName leftKey = .ok leftText)
    (bound : Reads s.input (UScalar.cast .Usize (UScalar.cast .U32 leftSlot)) (some value))
    (content : ValueCopyContent value)
    (text : PowerDiagnostics.Text) :
    let p := orderedProgram root lhs rhs op spelling (.input leftSlot leftKey) (.input rightSlot rightKey)
    (poll 1#u32 s.context = .ok true →
      RestatementView.Run (ValueCopyReturns value) (evaluate.answer.observed poll s p steps)
        (· = (.Err (.Runtime .Cancelled), s))) ∧
    (poll 1#u32 s.context = .ok false → readName rightKey = .ok rightText →
      Reads s.input (UScalar.cast .Usize (UScalar.cast .U32 rightSlot)) none →
      RestatementView.Run (ValueCopyReturns value) (evaluate.answer.observed poll s p steps)
        (fun result => result =
          (match afterFirst.checked_sub 1#usize with
           | none => .Err (.Failure (limitDiagnostic rhs (toStr "evaluate")))
           | some _ => .Err (.SemanticStop (missing rhs rightText)), s))) := by
  let p := orderedProgram root lhs rhs op spelling (.input leftSlot leftKey) (.input rightSlot rightKey)
  let site : Site := ⟨rhs, .Static (toStr "evaluate")⟩
  obtain ⟨m, pc, _, _, next⟩ := left_loaded share s poll steps afterFirst paid root lhs rhs op spelling (.input rightSlot rightKey)
    leftSlot leftKey leftText value active namedLeft bound content
  have input : Loaded p m (.Input 2#u32 (UScalar.cast .U32 rightSlot) 1#u32) site := by
    simp only [p, site, orderedProgram, Loaded, pc, OperandShape.code, OperandShape.sites,
      OperandShape.names, OperandShape.rightRegister, List.cons_append, List.nil_append, List.isEmpty_cons,
      Bool.false_eq_true, ↓reduceIte, index_one, and_self]
  constructor
  · intro stop
    exact run_returns (next (run_of_eq (returns := True) (input_cancelled input (pc ▸ stop))))
      (fun h => ⟨h, trivial⟩)
  · intro proceed named absent
    have keyAt : readIndex p.names 1#u32 = .ok rightKey := index_one _ _ _ _
    have advance : (m.pc + 1#u32 : Result U32) = .ok 2#u32 := by rw [pc]; rfl
    cases debit : afterFirst.checked_sub 1#usize with
    | none =>
      exact run_returns (next (run_of_eq (returns := True)
        (input_refused input (guard_limit text site p (toStr "evaluate") rfl (pc ▸ proceed) debit))))
        (fun h => ⟨h, trivial⟩)
    | some _ =>
      exact run_returns (next (run_of_eq (returns := True)
        (input_failed input (guard_active site p (pc ▸ proceed) debit) advance keyAt named absent text)))
        (fun h => ⟨h, trivial⟩)

private theorem index_two {T : Type} (a z x : T) (xs : List T)
    (bound : (a :: z :: x :: xs).length ≤ Usize.max) :
    readIndex (alloc.vec.Vec.from (a :: z :: x :: xs) bound) 2#u32 = .ok x := by
  have two : (UScalar.cast .Usize 2#u32).val = 2 := by
    rw [U32.cast_Usize_val_eq]
    scalar_tac
  change Slice.index_usize (alloc.vec.Vec.from (a :: z :: x :: xs) bound).slice (UScalar.cast .Usize 2#u32) = _
  rw [Slice.index_usize, Slice.getElem?_Usize_eq]
  change (match (alloc.vec.Vec.from (a :: z :: x :: xs) bound).val[(UScalar.cast .Usize 2#u32).val]? with
    | none => Result.fail .arrayOutOfBounds | some v => Result.ok v) = _
  rw [alloc.vec.Vec.from_val, two]
  rfl

theorem ordered_two_then_cancelled (share : SharedCopy)
    (s : Evaluation) (poll : U32 → Poll)
    (steps afterFirst : Usize) (paid : steps.checked_sub 1#usize = some afterFirst)
    (root lhs rhs : Span) (op : Op) (spelling : Str)
    (leftSlot rightSlot : Usize) (leftKey rightKey : Key) (leftText rightText : Str) (left right : Value)
    (active : poll 0#u32 s.context = .ok false) (proceed : poll 1#u32 s.context = .ok false)
    (stop : poll 2#u32 s.context = .ok true)
    (namedLeft : readName leftKey = .ok leftText) (namedRight : readName rightKey = .ok rightText)
    (boundLeft : Reads s.input (UScalar.cast .Usize (UScalar.cast .U32 leftSlot)) (some left))
    (boundRight : Reads s.input (UScalar.cast .Usize (UScalar.cast .U32 rightSlot)) (some right))
    (leftContent : ValueCopyContent left) (rightContent : ValueCopyContent right)
    (text : PowerDiagnostics.Text) :
    let p := orderedProgram root lhs rhs op spelling (.input leftSlot leftKey) (.input rightSlot rightKey)
    RestatementView.Run (ValueCopyReturns left ∧ ValueCopyReturns right)
      (evaluate.answer.observed poll s p steps)
      (fun result => result =
        (match afterFirst.checked_sub 1#usize with
         | none => .Err (.Failure (limitDiagnostic rhs (toStr "evaluate")))
         | some _ => .Err (.Runtime .Cancelled), s)) := by
  let p := orderedProgram root lhs rhs op spelling (.input leftSlot leftKey) (.input rightSlot rightKey)
  let site : Site := ⟨rhs, .Static (toStr "evaluate")⟩
  obtain ⟨m, pc, base, size, next⟩ := left_loaded share s poll steps afterFirst paid root lhs rhs op spelling (.input rightSlot rightKey)
    leftSlot leftKey leftText left active namedLeft boundLeft leftContent
  have input : Loaded p m (.Input 2#u32 (UScalar.cast .U32 rightSlot) 1#u32) site := by
    unfold Loaded
    rw [pc]
    exact ⟨index_one _ _ _ _, index_one _ _ _ _⟩
  have keyAt : readIndex p.names 1#u32 = .ok rightKey := index_one _ _ _ _
  have advance : (m.pc + 1#u32 : Result U32) = .ok 2#u32 := by rw [pc]; rfl
  cases debit : afterFirst.checked_sub 1#usize with
  | none =>
    exact run_returns (next (run_of_eq (returns := True)
      (input_refused input (guard_limit text site p (toStr "evaluate") rfl (pc ▸ proceed) debit))))
      (fun h => ⟨h.1, trivial⟩)
  | some _ =>
    obtain ⟨loaded, write, atTwo, _, _⟩ :=
      write_temporary { m with pc := 2#u32 } right 2#u32 base (by scalar_tac)
    have binary : Loaded p loaded (.Binary op 0#u32 (.Temp 1#u32) (.Temp 2#u32)) ⟨root, .Static spelling⟩ := by
      unfold Loaded
      rw [atTwo]
      exact ⟨index_two _ _ _ _ _, index_two _ _ _ _ _⟩
    exact run_returns (next (input_continues input (guard_active site p (pc ▸ proceed) debit)
      advance keyAt namedRight boundRight (value_copy share right rightContent) write
      (run_of_eq (returns := True) (binary_cancelled binary (atTwo ▸ stop)))))
      (fun h => ⟨h.1, h.2, trivial⟩)

theorem ordered_left_then_cancelled (share : SharedCopy)
    (s : Evaluation) (poll : U32 → Poll)
    (steps afterFirst : Usize) (paid : steps.checked_sub 1#usize = some afterFirst)
    (root lhs rhs : Span) (op : Op) (spelling : Str)
    (slot : Usize) (key : Key) (keyText : Str) (value : Value) (right : OperandShape)
    (literal : right.names = []) (active : poll 0#u32 s.context = .ok false)
    (stop : poll 1#u32 s.context = .ok true) (named : readName key = .ok keyText)
    (bound : Reads s.input (UScalar.cast .Usize (UScalar.cast .U32 slot)) (some value))
    (content : ValueCopyContent value) :
    let p := orderedProgram root lhs rhs op spelling (.input slot key) right
    RestatementView.Run (ValueCopyReturns value) (evaluate.answer.observed poll s p steps)
      (· = (.Err (.Runtime .Cancelled), s)) := by
  let p := orderedProgram root lhs rhs op spelling (.input slot key) right
  obtain ⟨m, pc, _, _, next⟩ := left_loaded share s poll steps afterFirst paid root lhs rhs op spelling right
    slot key keyText value active named bound content
  have binary : Loaded p m (.Binary op 0#u32 (.Temp 1#u32) (.Constant 0#u32)) ⟨root, .Static spelling⟩ := by
    unfold Loaded
    rw [pc]
    cases right with
    | input j k => simp [OperandShape.names] at literal
    | number n => exact ⟨index_one _ _ _ _, index_one _ _ _ _⟩
    | null => exact ⟨index_one _ _ _ _, index_one _ _ _ _⟩
    | boolean b => exact ⟨index_one _ _ _ _, index_one _ _ _ _⟩
  exact run_returns (next (run_of_eq (returns := True) (binary_cancelled binary (pc ▸ stop))))
    (fun h => ⟨h, trivial⟩)

theorem ordered_right_then_cancelled (share : SharedCopy)
    (s : Evaluation) (poll : U32 → Poll)
    (steps afterFirst : Usize) (paid : steps.checked_sub 1#usize = some afterFirst)
    (root lhs rhs : Span) (op : Op) (spelling : Str)
    (slot : Usize) (key : Key) (keyText : Str) (value : Value) (left : OperandShape)
    (literal : left.names = []) (active : poll 0#u32 s.context = .ok false)
    (stop : poll 1#u32 s.context = .ok true) (named : readName key = .ok keyText)
    (bound : Reads s.input (UScalar.cast .Usize (UScalar.cast .U32 slot)) (some value))
    (content : ValueCopyContent value) :
    let p := orderedProgram root lhs rhs op spelling left (.input slot key)
    RestatementView.Run (ValueCopyReturns value) (evaluate.answer.observed poll s p steps)
      (· = (.Err (.Runtime .Cancelled), s)) := by
  let p := orderedProgram root lhs rhs op spelling left (.input slot key)
  let site : Site := ⟨rhs, .Static (toStr "evaluate")⟩
  change RestatementView.Run _ (evaluate.answer.observed poll s p steps) _
  obtain ⟨m, made, pc, base, size⟩ := initial_machine p
  rw [start_run_result made (initial_budget steps)]
  have loaded : Loaded p m (.Input 1#u32 (UScalar.cast .U32 slot) 0#u32) site := by
    unfold Loaded
    rw [pc]
    cases left with
    | input j k => simp [OperandShape.names] at literal
    | number n => exact ⟨index_zero _ _ _, index_zero _ _ _⟩
    | null => exact ⟨index_zero _ _ _, index_zero _ _ _⟩
    | boolean b => exact ⟨index_zero _ _ _, index_zero _ _ _⟩
  have keyAt : readIndex p.names 0#u32 = .ok key := by
    cases left with
    | input j k => simp [OperandShape.names] at literal
    | number n => exact index_zero _ _ _
    | null => exact index_zero _ _ _
    | boolean b => exact index_zero _ _ _
  have advance : (m.pc + 1#u32 : Result U32) = .ok 1#u32 := by rw [pc]; rfl
  have length : m.registers.val.length = 2 := by
    rw [size, U32.cast_Usize_val_eq]
    simp only [p, orderedProgram, literal, List.isEmpty_nil, ↓reduceIte]
    scalar_tac
  obtain ⟨seen, write, atOne, _, _⟩ :=
    write_temporary { m with pc := 1#u32 } value 1#u32 base (by scalar_tac)
  have binary : Loaded p seen (.Binary op 0#u32 (.Constant 0#u32) (.Temp 1#u32)) ⟨root, .Static spelling⟩ := by
    unfold Loaded
    rw [atOne]
    cases left with
    | input j k => simp [OperandShape.names] at literal
    | number n => exact ⟨index_one _ _ _ _, index_one _ _ _ _⟩
    | null => exact ⟨index_one _ _ _ _, index_one _ _ _ _⟩
    | boolean b => exact ⟨index_one _ _ _ _, index_one _ _ _ _⟩
  exact run_returns (input_continues loaded
    (guard_active site p (pc ▸ active) paid)
    advance keyAt named bound (value_copy share value content) write
    (run_of_eq (returns := True) (binary_cancelled binary (atOne ▸ stop))))
    (fun h => ⟨h, trivial⟩)

private theorem address_first :
    (0#usize + UScalar.cast .Usize 0#u32 : Result Usize) = .ok 0#usize := by
  have cast : UScalar.cast .Usize 0#u32 = 0#usize := by
    apply UScalar.eq_of_val_eq
    rw [U32.cast_Usize_val_eq]
    scalar_tac
  rw [cast]
  obtain ⟨r, result, val⟩ := NumberInputs.checked
    (Usize.add_spec (x := 0#usize) (y := 0#usize) (by scalar_tac))
  rw [result, show r = 0#usize by apply UScalar.eq_of_val_eq; scalar_tac]

private theorem write_first (pc : U32) (a z v : Value) :
    Machine.write (machineAt pc a z) 0#u32 v = .ok (machineAt pc v z) := by
  simp only [Machine.write, machineAt, lift, address_first, index_mut_first, Std.bind_ok,
    Std.uncurry_apply_pair]

private theorem take_first (pc : U32) (a z : Value) :
    Machine.take_temp (machineAt pc a z) 0#u32 = .ok (a, machineAt pc .Null z) := by
  simp only [Machine.take_temp, machineAt, lift, address_first, index_mut_first,
    Std.bind_ok, Std.uncurry_apply_pair, core.mem.replace]

theorem ordered_numbers (s t : Evaluation) (poll : U32 → Poll)
    (steps left : Usize) (paid : steps.checked_sub 1#usize = some left)
    (root lhs rhs : Span) (op : Op) (spelling : Str) (a z : Number) (out : Outcome Value)
    (leftReturns : ValueCopyReturns (.Number a)) (leftContent : ValueCopyContent (.Number a))
    (rightReturns : ValueCopyReturns (.Number z)) (rightContent : ValueCopyContent (.Number z))
    (active : poll 0#u32 s.context = .ok false)
    (binary : operate_binary s root op (.Number a) (.Number z) = .ok (out, t)) :
    evaluate.answer.observed poll s (orderedProgram root lhs rhs op spelling (.number a) (.number z)) steps =
      .ok (out, t) := by
  let p := orderedProgram root lhs rhs op spelling (.number a) (.number z)
  let site : Site := ⟨root, .Static spelling⟩
  let before := machineAt 0#u32 .Null .Null
  let ready := machineAt 1#u32 .Null .Null
  let after : StepBudget := ⟨left⟩
  have execute : Loaded p before (.Binary op 0#u32 (.Constant 0#u32) (.Constant 1#u32)) site :=
    ⟨index_zero _ _ _, index_zero _ _ _⟩
  have guard : checked (poll before.pc) ⟨steps⟩ s.context site p = .ok (.Ok (), after) :=
    guard_active site p active paid
  have pc : (before.pc + 1#u32 : Result U32) = .ok 1#u32 := rfl
  have left : Machine.read ready p (.Constant 0#u32) = .ok (.Number a, ready) :=
    read_constant p ready 0#u32 _ (index_zero _ _ _) (numeric_copy_returned a leftReturns leftContent)
  have right : Machine.read ready p (.Constant 1#u32) = .ok (.Number z, ready) :=
    read_constant p ready 1#u32 _ (index_one _ _ _ _) (numeric_copy_returned z rightReturns rightContent)
  apply start_run (initial_two p rfl) (initial_budget steps)
  cases out with
  | Err f => exact binary_failed execute guard pc left right binary
  | Ok value =>
    have next := binary_applied execute guard pc left right binary (write_first 1#u32 .Null .Null value)
    rw [next]
    have finish : Loaded p (machineAt 1#u32 value .Null) (.Finish 0#u32) site :=
      ⟨index_one _ _ _ _, index_one _ _ _ _⟩
    exact finish_instruction finish (show (1#u32 + 1#u32 : Result U32) = .ok 2#u32 from rfl)
      (take_first 2#u32 value .Null)

end
end Feelite.OrderingEvaluation
