import CallLiteralLowering

open Aeneas Aeneas.Std

namespace Feelite.CallInstructions

open OperandCall.value (Value)
open LinearScalarExtract.eval.linear (LinearProgram)
open LinearScalarExtract.eval.source_eval (Machine)
open LinearScalarExtract.eval.state (StepBudget)
open CallLowering (vector)

noncomputable section

def registers (pc : U32) (values : alloc.vec.Vec Value) : Machine :=
  ⟨values, 0#usize, pc, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _,
    alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩

theorem index_vector {T : Type} (items : List T) (bound : items.length ≤ Usize.max)
    {index : U32} {idx : Nat} {value : T}
    (offset : index.val = idx) (found : items[idx]? = some value) :
    Index (vector items bound) index = .ok value := by
  change Slice.index_usize (alloc.vec.Vec.from items bound).slice (UScalar.cast .Usize index) = _
  rw [Slice.index_usize, Slice.getElem?_Usize_eq]
  change (match (alloc.vec.Vec.from items bound).val[(UScalar.cast .Usize index).val]? with
    | none => Result.fail .arrayOutOfBounds | some x => Result.ok x) = _
  rw [U32.cast_Usize_val_eq, alloc.vec.Vec.from_val, offset, found]

theorem initial_two {program : LinearProgram} (count : program.registers = 2#u32) :
    Machine.new program (.new _) = .ok (registers 0#u32 (vector [.Null, .Null])) := by
  have cast : UScalar.cast .Usize 2#u32 = 2#usize := by
    apply UScalar.eq_of_val_eq
    rw [U32.cast_Usize_val_eq]
    scalar_tac
  have cloned : LinearScalarExtract.value.Value.Insts.CoreCloneClone.clone .Null = .ok .Null := rfl
  obtain ⟨v, eq, vals, _⟩ := NumberInputs.checked
    (NumberInputs.filled LinearScalarExtract.value.Value.Insts.CoreCloneClone .Null 2#usize cloned)
  have contents : v = vector [.Null, .Null] := by
    apply alloc.vec.Vec.ext
    rw [vals, vector, alloc.vec.Vec.from_val, show (2#usize).val = 2 by scalar_tac]
    rfl
  simp only [Machine.new, count, lift, cast, Std.bind_ok, eq, contents, registers]

theorem initial_three {program : LinearProgram} (count : program.registers = 3#u32) :
    Machine.new program (.new _) = .ok (registers 0#u32 (vector [.Null, .Null, .Null])) := by
  have cast : UScalar.cast .Usize 3#u32 = 3#usize := by
    apply UScalar.eq_of_val_eq
    rw [U32.cast_Usize_val_eq]
    scalar_tac
  have cloned : LinearScalarExtract.value.Value.Insts.CoreCloneClone.clone .Null = .ok .Null := rfl
  obtain ⟨v, eq, vals, _⟩ := NumberInputs.checked
    (NumberInputs.filled LinearScalarExtract.value.Value.Insts.CoreCloneClone .Null 3#usize cloned)
  have contents : v = vector [.Null, .Null, .Null] := by
    apply alloc.vec.Vec.ext
    rw [vals, vector, alloc.vec.Vec.from_val, show (3#usize).val = 3 by scalar_tac]
    rfl
  simp only [Machine.new, count, lift, cast, Std.bind_ok, eq, contents, registers]

theorem initial_budget : StepBudget.new = .ok ⟨1000000#usize⟩ := by
  simp [StepBudget.new, LinearScalarExtract.eval.state.MAX_STEPS]

theorem write_at {items : List Value} {bound : items.length ≤ Usize.max} (pc reg : U32)
    (offset : Nat) (old new : Value)
    (present : items[offset]? = some old)
    (sum : (0#usize + UScalar.cast .Usize reg : Result Usize) = .ok (UScalar.cast .Usize reg))
    (index : reg.val = offset) :
    (registers pc (vector items bound)).write reg new =
      .ok (registers pc (vector (items.set offset new) (by simpa using bound))) := by
  have found := index_vector items bound index present
  change Slice.index_usize (vector items bound).slice (UScalar.cast .Usize reg) = .ok old at found
  simp only [Machine.write, registers, lift, sum, Std.bind_ok, Std.uncurry_apply_pair,
    alloc.vec.Vec.index_mut, Slice.index_mut_usize, found, bind_tc_ok, pure_tc_eq,
    Slice.set, U32.cast_Usize_val_eq, index, Slice.setAtNat]
  simp [vector, alloc.vec.Vec.from]

theorem take_at {items : List Value} {bound : items.length ≤ Usize.max} (pc reg : U32)
    (offset : Nat) (value : Value)
    (present : items[offset]? = some value)
    (sum : (0#usize + UScalar.cast .Usize reg : Result Usize) = .ok (UScalar.cast .Usize reg))
    (index : reg.val = offset) :
    (registers pc (vector items bound)).take_temp reg =
      .ok (value, registers pc (vector (items.set offset .Null) (by simpa using bound))) := by
  have found := index_vector items bound index present
  change Slice.index_usize (vector items bound).slice (UScalar.cast .Usize reg) = .ok value at found
  simp only [Machine.take_temp, registers, lift, sum, Std.bind_ok, Std.uncurry_apply_pair,
    alloc.vec.Vec.index_mut, Slice.index_mut_usize, found, bind_tc_ok, pure_tc_eq,
    Slice.set, U32.cast_Usize_val_eq, index, Slice.setAtNat, core.mem.replace]
  simp [vector, alloc.vec.Vec.from]

theorem zero_register (reg : U32) :
    (0#usize + UScalar.cast .Usize reg : Result Usize) = .ok (UScalar.cast .Usize reg) := by
  obtain ⟨answer, done, size⟩ := NumberInputs.checked
    (Usize.add_spec (x := 0#usize) (y := UScalar.cast .Usize reg) (by scalar_tac))
  rw [done]
  congr 1
  apply UScalar.eq_of_val_eq
  scalar_tac

theorem copy_admitted {program : LinearProgram}
    {state : PowerBudgetExtract.eval.state.Evaluation} {site : LinearScalarExtract.eval.linear.Site}
    {pc next dest index : U32} {offset : Nat}
    {before after : StepBudget}
    {items : List Value} {bound : items.length ≤ Usize.max} {old value : Value}
    (instruction : At program pc (.Copy dest (.Constant index)) site)
    (constant : Index program.constants index = .ok value)
    (cloned : LinearScalarExtract.value.Value.Insts.CoreCloneClone.clone value = .ok value)
    (present : items[offset]? = some old) (slot : dest.val = offset)
    (admitted : StepBudget.spend_step before state.context = .ok (.Ok (), after))
    (advance : (pc + 1#u32 : Result U32) = .ok next) :
    LinearScalarExtract.eval.source_eval.step state program (registers pc (vector items bound)) before =
      .ok (.Ok .Continue, state, registers next (vector (items.set offset value) (by simpa using bound)), after) := by
  rw [step_copy state before dest (.Constant index) instruction,
    guarded_admitted (pc := next) admitted advance, read_constant index value constant cloned]
  simp only [Std.bind_ok, Std.uncurry_apply_pair, writeOutcome]
  change (do let m ← (registers next (vector items bound)).write dest value
             (.ok (.Ok .Continue, state, m, after) : StepResult)) = _
  simp only [write_at next dest offset old value present (zero_register _) slot, bind_tc_ok]

def oneWindow : core.ops.range.Range Usize := ⟨1#usize, 2#usize⟩

def oneArgument (value : Value) : Slice Value := Slice.from [value] (by simp; scalar_tac)

theorem read_one (pc : U32) (first argument : Value) :
    ArgumentsAt (registers pc (vector [first, argument])) oneWindow = .ok (oneArgument argument) := by
  obtain ⟨read, found, vals, _⟩ := NumberInputs.checked
    (alloc.vec.Vec.index_Range_spec (vector [first, argument]) oneWindow (by decide) (by change (2#usize).val ≤ 2; scalar_tac))
  refine found.trans (congrArg Result.ok (Slice.ext _ _ ?_))
  rw [vals, oneArgument, Slice.from_val, vector, alloc.vec.Vec.from_val]
  rfl

theorem clear_one (pc : U32) (first argument : Value) :
    clearArguments (registers pc (vector [first, argument])) oneWindow =
      .ok (registers pc (vector [first, .Null])) := by
  let values : alloc.vec.Vec Value := vector [first, argument]
  obtain ⟨⟨read, put⟩, found, vals, length, splice⟩ := NumberInputs.checked
    (alloc.vec.Vec.index_mut_Range_spec values oneWindow (by decide) (by change (2#usize).val ≤ 2; scalar_tac))
  have lengthOne : read.length = 1 := by rw [length]; rfl
  have clone : (LinearScalarExtract.value.Value.Insts.CoreCloneClone.clone Value.Null : Result Value)
      ⦃ fun v => v = .Null ⦄ := by
    rw [show LinearScalarExtract.value.Value.Insts.CoreCloneClone.clone Value.Null = .ok .Null by rfl]
    simp [Aeneas.Std.WP.spec_ok]
  obtain ⟨cleared, filled, _, elements⟩ := NumberInputs.checked
    (core.slice.Slice.fill.spec LinearScalarExtract.value.Value.Insts.CoreCloneClone read .Null clone)
  have registersEqual : put cleared = vector [first, .Null] := by
    apply alloc.vec.Vec.ext
    rw [splice, alloc.vec.Vec.setSlice!, alloc.vec.Vec.val, Slice.setSlice!_val, elements, lengthOne]
    rfl
  simp only [clearArguments, registers, show (vector [first, argument] : alloc.vec.Vec Value) = values by rfl,
    found, Std.bind_ok, Std.uncurry_apply_pair, filled, registersEqual]

theorem single_window (pc : U32) (first argument : Value) :
    ArgumentWindow (registers pc (vector [first, argument])) 1#u32 1#u32
      oneWindow (oneArgument argument) := by
  have cast : UScalar.cast .Usize 1#u32 = 1#usize := by
    apply UScalar.eq_of_val_eq
    rw [U32.cast_Usize_val_eq]
    scalar_tac
  refine ⟨?_, ?_, read_one pc first argument⟩
  · simpa only [registers, cast, oneWindow] using zero_register 1#u32
  · simp only [cast, oneWindow]
    obtain ⟨answer, done, size⟩ := NumberInputs.checked
      (Usize.add_spec (x := 1#usize) (y := 1#usize) (by scalar_tac))
    rw [done]
    congr 1
    apply UScalar.eq_of_val_eq
    scalar_tac

def twoWindow : core.ops.range.Range Usize := ⟨1#usize, 3#usize⟩

def twoArguments (left right : Value) : Slice Value := Slice.from [left,right] (by simp; scalar_tac)

theorem read_two (pc : U32) (first left right : Value) :
    ArgumentsAt (registers pc (vector [first, left, right])) twoWindow = .ok (twoArguments left right) := by
  obtain ⟨read, found, vals, _⟩ := NumberInputs.checked
    (alloc.vec.Vec.index_Range_spec (vector [first, left, right]) twoWindow (by decide) (by change (3#usize).val ≤ 3; scalar_tac))
  refine found.trans (congrArg Result.ok (Slice.ext _ _ ?_))
  rw [vals, twoArguments, Slice.from_val, vector, alloc.vec.Vec.from_val]
  rfl

theorem clear_two (pc : U32) (first left right : Value) :
    clearArguments (registers pc (vector [first, left, right])) twoWindow =
      .ok (registers pc (vector [first, .Null, .Null])) := by
  let values : alloc.vec.Vec Value := vector [first, left, right]
  obtain ⟨⟨read, put⟩, found, vals, length, splice⟩ := NumberInputs.checked
    (alloc.vec.Vec.index_mut_Range_spec values twoWindow (by decide) (by change (3#usize).val ≤ 3; scalar_tac))
  have lengthTwo : read.length = 2 := by rw [length]; rfl
  have clone : (LinearScalarExtract.value.Value.Insts.CoreCloneClone.clone Value.Null : Result Value)
      ⦃ fun v => v = .Null ⦄ := by
    rw [show LinearScalarExtract.value.Value.Insts.CoreCloneClone.clone Value.Null = .ok .Null by rfl]
    simp [Aeneas.Std.WP.spec_ok]
  obtain ⟨cleared, filled, _, elements⟩ := NumberInputs.checked
    (core.slice.Slice.fill.spec LinearScalarExtract.value.Value.Insts.CoreCloneClone read .Null clone)
  have registersEqual : put cleared = vector [first, .Null, .Null] := by
    apply alloc.vec.Vec.ext
    rw [splice, alloc.vec.Vec.setSlice!, alloc.vec.Vec.val, Slice.setSlice!_val, elements, lengthTwo]
    rfl
  simp only [clearArguments, registers, show (vector [first, left, right] : alloc.vec.Vec Value) = values by rfl,
    found, Std.bind_ok, Std.uncurry_apply_pair, filled, registersEqual]

theorem double_window (pc : U32) (first left right : Value) :
    ArgumentWindow (registers pc (vector [first, left, right])) 1#u32 2#u32
      twoWindow (twoArguments left right) := by
  have cast : UScalar.cast .Usize 1#u32 = 1#usize := by
    apply UScalar.eq_of_val_eq
    rw [U32.cast_Usize_val_eq]
    scalar_tac
  refine ⟨?_, ?_, read_two pc first left right⟩
  · simpa only [registers, cast, twoWindow] using zero_register 1#u32
  · have castTwo : UScalar.cast .Usize 2#u32 = 2#usize := by
      apply UScalar.eq_of_val_eq
      rw [U32.cast_Usize_val_eq]
      scalar_tac
    simp only [castTwo, twoWindow]
    obtain ⟨answer, done, size⟩ := NumberInputs.checked
      (Usize.add_spec (x := 1#usize) (y := 2#usize) (by scalar_tac))
    rw [done]
    congr 1
    apply UScalar.eq_of_val_eq
    scalar_tac

end
end Feelite.CallInstructions
