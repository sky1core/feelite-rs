import ArithmeticAllocation
import ArithmeticRun

namespace Feelite.NestedArithmetic

open Aeneas Aeneas.Std
open OperandCall.value (Value)
open RestatementView (IsNarrow WideCopyValue StoreReturns)
open BoundarySpec (Number)
open LinearArithmeticExtract.eval.linear (LinearProgram Operand)
open LinearArithmeticExtract.eval.source_eval (Machine)

noncomputable section

theorem vec_index {T : Type} (table : alloc.vec.Vec T) (index : U32) {value : T}
    (found : table.val[index.val]? = some value) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) table (UScalar.cast .Usize index) =
      .ok value := by
  change Slice.index_usize table.slice (UScalar.cast .Usize index) = _
  rw [Slice.index_usize, Slice.getElem?_Usize_eq, U32.cast_Usize_val_eq]
  change (match table.val[index.val]? with
    | none => Result.fail .arrayOutOfBounds | some x => Result.ok x) = _
  rw [found]

private theorem index_mut {T : Type} (table : alloc.vec.Vec T) (index : U32) {value : T}
    (found : table.val[index.val]? = some value) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) table (UScalar.cast .Usize index) =
      .ok (value, table.set (UScalar.cast .Usize index)) := by
  have get : Slice.index_usize table.slice (UScalar.cast .Usize index) = .ok value := vec_index table index found
  simp only [alloc.vec.Vec.index_mut, Slice.index_mut_usize,
    get, bind_tc_ok, pure_tc_eq]
  rfl

def update_register (machine : Machine) (index : U32) (value : Value) : Machine :=
  { machine with registers := machine.registers.set (UScalar.cast .Usize index) value }

theorem update_items (machine : Machine) (index : U32) (value : Value) :
    (update_register machine index value).registers.val = machine.registers.val.set index.val value := by
  simp [update_register]

theorem update_other (machine : Machine) (dest reg : U32) (value : Value) (distinct : dest.val ≠ reg.val) :
    (update_register machine dest value).registers.val[reg.val]? = machine.registers.val[reg.val]? := by
  rw [update_items, List.getElem?_set_ne distinct]

theorem update_self (machine : Machine) (dest : U32) (value : Value)
    (fits : dest.val < machine.registers.val.length) :
    (update_register machine dest value).registers.val[dest.val]? = some value := by
  rw [update_items, List.getElem?_set_self fits]

theorem machine_initial (program : LinearProgram) :
    ∃ machine, Machine.new program (.new _) = .ok machine ∧ machine.base = 0#usize ∧
      machine.pc = 0#u32 ∧ machine.registers.val.length = program.registers.val := by
  have cloned : LinearArithmeticExtract.value.Value.Insts.CoreCloneClone.clone .Null = .ok .Null := rfl
  obtain ⟨v, made, _, length⟩ := NumberInputs.checked (NumberInputs.filled
    LinearArithmeticExtract.value.Value.Insts.CoreCloneClone .Null (UScalar.cast .Usize program.registers) cloned)
  simp only [Machine.new, lift, made, Std.bind_ok]
  exact ⟨_, rfl, rfl, rfl, by simpa [U32.cast_Usize_val_eq] using length⟩

private theorem register_address (machine : Machine) (index : U32) (base : machine.base = 0#usize) :
    (machine.base + UScalar.cast .Usize index : Result Usize) = .ok (UScalar.cast .Usize index) := by
  obtain ⟨address, eq, val⟩ := NumberInputs.checked
    (Usize.add_spec (x := machine.base) (y := UScalar.cast .Usize index) (by rw [base]; scalar_tac))
  rw [eq, Result.ok.injEq]
  apply UScalar.eq_of_val_eq
  rw [val, base]
  scalar_tac

theorem write_register (machine : Machine) (index : U32) (value : Value)
    (base : machine.base = 0#usize) (fits : index.val < machine.registers.val.length) :
    Machine.write machine index value = .ok (update_register machine index value) := by
  have found := List.getElem?_eq_getElem fits
  simp only [Machine.write, lift, register_address machine index base, Std.bind_ok,
    index_mut machine.registers index found, Std.uncurry_apply_pair, update_register]

theorem take_register (machine : Machine) (index : U32) (value : Value)
    (base : machine.base = 0#usize) (found : machine.registers.val[index.val]? = some value) :
    Machine.take_temp machine index = .ok (value, update_register machine index .Null) := by
  simp only [Machine.take_temp, lift, register_address machine index base, Std.bind_ok,
    index_mut machine.registers index found, Std.uncurry_apply_pair, core.mem.replace, update_register]

theorem read_register (machine : Machine) (program : LinearProgram) (index : U32) (n : Number)
    (base : machine.base = 0#usize) (found : machine.registers.val[index.val]? = some (.Number n)) :
    Machine.read machine program (.Temp index) =
      .ok (.Number n, update_register machine index .Null) :=
  take_register machine index (.Number n) base found

def OperandContains (program : LinearProgram) (machine : Machine) (out : Operand) (n : Number) : Prop :=
  match out with
  | .Constant index => program.constants.val[index.val]? = some (.Number n)
  | .Temp index => machine.registers.val[index.val]? = some (.Number n)
  | .Root _ | .Local _ => False

def consumed (machine : Machine) (out : Operand) : Machine :=
  match out with
  | .Temp index => update_register machine index .Null
  | .Constant _ | .Root _ | .Local _ => machine

def CopyContent (program : LinearProgram) (m : Machine) (operand : Operand) : Prop :=
  match operand with
  | .Temp _ => True
  | _ => ∀ n, m.borrow_operand program operand = .ok (.Number n) → IsNarrow n ∨ WideCopyValue

def OperandRepresentation (e : OutcomeCall.syntax.ast.Expr) (q : ℚ) (out : Operand) (n : Number) : Prop :=
  match out with
  | .Constant _ => (IsNarrow n ∨ WideCopyValue) → Representation e q n
  | _ => Representation e q n

def CanReturn (m : Result α) : Prop := StoreReturns ∨ ∃ out, m = .ok out

theorem CanReturn.before_bind {α β : Type} {m : Result α} {next : α → Result β}
    (h : CanReturn (Std.bind m next)) : CanReturn m :=
  h.imp id (by
    rintro ⟨out, returned⟩
    obtain ⟨x, eq, _⟩ := bind_result returned
    exact ⟨x, eq⟩)

private theorem constant_borrowed (machine : Machine) (program : LinearProgram) (index : U32) (n : Number)
    (found : OperandContains program machine (.Constant index) n) :
    machine.borrow_operand program (.Constant index) = .ok (.Number n) := by
  simp only [Machine.borrow_operand, lift, vec_index program.constants index found, Std.bind_ok]

theorem OperandRepresentation.of_copy {e q out n} (rep : OperandRepresentation e q out n)
    {program machine} (contains : OperandContains program machine out n)
    (content : CopyContent program machine out) : Representation e q n := by
  cases out with
  | Constant index => exact rep (content n (constant_borrowed machine program index n contains))
  | Temp _ => exact rep
  | Root | Local => exact contains.elim

theorem read_number (machine : Machine) (program : LinearProgram) (out : Operand) (n : Number)
    (base : machine.base = 0#usize) (contains : OperandContains program machine out n)
    (content : CopyContent program machine out)
    (ready : CanReturn (Machine.read machine program out)) :
    Machine.read machine program out = .ok (.Number n, consumed machine out) := by
  cases out with
  | Constant index =>
    have h := content n (constant_borrowed machine program index n contains)
    simp only [Machine.read, lift, vec_index program.constants index contains, Std.bind_ok,
      LinearArithmeticExtract.value.Value.Insts.CoreCloneClone.clone, Std.bind_assoc] at ready ⊢
    cases n with
    | Narrow n => simp only [copy_number (.Narrow n), Std.bind_ok, consumed]
    | Wide p =>
      have clone := copy_number (.Wide p) (h.resolve_left (fun h => h))
      obtain ⟨out, returned⟩ : ∃ out,
          LinearArithmeticExtract.number.Number.Insts.CoreCloneClone.clone (.Wide p) = .ok out :=
        ready.before_bind.elim (fun ret => clone.2 (ret.2 p)) id
      rw [returned, clone.1 out returned, Std.bind_ok]
      rfl
  | Temp index => exact read_register machine program index n base contains
  | Root | Local => exact contains.elim

theorem consumed_base (machine : Machine) (out : Operand) : (consumed machine out).base = machine.base := by
  cases out <;> rfl

theorem consumed_pc (machine : Machine) (out : Operand) : (consumed machine out).pc = machine.pc := by
  cases out <;> rfl

theorem consumed_capacity (machine : Machine) (out : Operand) :
    (consumed machine out).registers.val.length = machine.registers.val.length := by
  cases out with
  | Temp index => simp only [consumed, update_items, List.length_set]
  | Constant | Root | Local => rfl

theorem right_survives_read {a b s t u left right}
    (lhs : Lowered a none s left t) (rhs : Lowered b none t right u)
    (machine : Machine) (program : LinearProgram) (x y : Number)
    (leftValue : OperandContains program machine left x) (rightValue : OperandContains program machine right y) :
    OperandContains program (consumed machine left) right y := by
  cases right with
  | Constant => exact rightValue
  | Root | Local => exact rightValue.elim
  | Temp right =>
    cases left with
    | Constant => exact rightValue
    | Root | Local => exact leftValue.elim
    | Temp left =>
      exact (update_other machine left right .Null (Nat.ne_of_lt (sibling_temporaries lhs rhs))).trans rightValue


structure RegisterFrame (mark : U32) (destination : Option U32) (first last : Machine) : Prop where
  base : last.base = first.base
  capacity : last.registers.val.length = first.registers.val.length
  kept : ∀ reg : U32, reg.val < mark.val → destination ≠ some reg →
    last.registers.val[reg.val]? = first.registers.val[reg.val]?

theorem RegisterFrame.same (mark : U32) (destination : Option U32) (m : Machine) :
    RegisterFrame mark destination m m :=
  ⟨rfl, rfl, fun _ _ _ => rfl⟩

theorem RegisterFrame.then {mark destination a b c}
    (first : RegisterFrame mark destination a b) (last : RegisterFrame mark destination b c) :
    RegisterFrame mark destination a c :=
  ⟨last.base.trans first.base, last.capacity.trans first.capacity,
    fun reg low keep => (last.kept reg low keep).trans (first.kept reg low keep)⟩

theorem RegisterFrame.relax {low high : U32} {destination a b}
    (frame : RegisterFrame high none a b) (mark : low.val ≤ high.val) :
    RegisterFrame low destination a b :=
  ⟨frame.base, frame.capacity, fun reg earlier _ => frame.kept reg (earlier.trans_le mark) (by simp)⟩

theorem advance_frame (machine : Machine) (pc mark : U32) (destination : Option U32) :
    RegisterFrame mark destination machine { machine with pc } :=
  ⟨rfl, rfl, fun _ _ _ => rfl⟩

theorem write_frame (m : Machine) (mark dest : U32) (destination : Option U32) (value : Value)
    (writes : mark.val ≤ dest.val ∨ destination = some dest) :
    RegisterFrame mark destination m (update_register m dest value) := by
  refine ⟨rfl, by rw [update_items, List.length_set], ?_⟩
  intro reg low keep
  apply update_other
  intro same
  rcases writes with bound | atDest
  · omega
  · exact keep (atDest.trans (congrArg some (UScalar.eq_of_val_eq same)))

theorem read_frame (m : Machine) (mark : U32) (destination : Option U32) (out : Operand)
    (reads : ReadsFrom mark out) : RegisterFrame mark destination m (consumed m out) := by
  cases out with
  | Temp reg => exact write_frame m mark reg destination .Null (.inl reads)
  | Constant => exact RegisterFrame.same _ _ _
  | Root | Local => exact reads.elim

theorem OperandContains.framed {program a b out n mark}
    (present : OperandContains program a out n) (frame : RegisterFrame mark none a b)
    {start : U32} (live : OperandIn out start mark none) :
    OperandContains program b out n := by
  cases out with
  | Constant => exact present
  | Temp reg => exact (frame.kept reg live.2 (by simp)).trans present
  | Root | Local => exact present.elim

end
end Feelite.NestedArithmetic
