import IntervalInstructions
import IntervalLowering
import NumberInputs

open Aeneas Aeneas.Std

namespace Feelite.IntervalMachine

open OperandCall.value (Value)
open feelite.number (Number)
open LinearIntervalExtract.eval.linear (LinearProgram)
open LinearIntervalExtract.eval.source_eval (Machine Iteration)
open LinearIntervalExtract.eval.state (StepBudget)

noncomputable section

abbrev vector {T : Type} (items : List T) (bound : items.length ≤ Usize.max := by simp; scalar_tac) :=
  alloc.vec.Vec.from items bound

def machine (pc : U32) (values : alloc.vec.Vec Value) (rows : alloc.vec.Vec Iteration) : Machine :=
  ⟨values, 0#usize, pc, alloc.vec.Vec.new _, rows, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩

abbrev Index {T : Type} (items : alloc.vec.Vec T) (i : U32) :=
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) items (UScalar.cast .Usize i)

theorem index_vector {T : Type} (items : List T) (bound : items.length ≤ Usize.max)
    {index : U32} {idx : Nat} {value : T}
    (offset : index.val = idx) (found : items[idx]? = some value) :
    Index (vector items bound) index = .ok value := by
  change Slice.index_usize (alloc.vec.Vec.from items bound).slice (UScalar.cast .Usize index) = _
  rw [Slice.index_usize, Slice.getElem?_Usize_eq]
  change (match (alloc.vec.Vec.from items bound).val[(UScalar.cast .Usize index).val]? with
    | none => Result.fail .arrayOutOfBounds | some x => Result.ok x) = _
  rw [U32.cast_Usize_val_eq, alloc.vec.Vec.from_val, offset, found]

theorem initial {program : LinearProgram} :
    Machine.new program (.new _) = .ok
      (machine 0#u32 (vector (List.replicate program.registers.val .Null)
        (by simp only [List.length_replicate]; scalar_tac)) (alloc.vec.Vec.new _)) := by
  let width := UScalar.cast .Usize program.registers
  have cloned : LinearIntervalExtract.value.Value.Insts.CoreCloneClone.clone .Null = .ok .Null := rfl
  obtain ⟨v, eq, vals, _⟩ := NumberInputs.checked
    (NumberInputs.filled LinearIntervalExtract.value.Value.Insts.CoreCloneClone .Null width cloned)
  have contents : v = vector (List.replicate program.registers.val .Null)
      (by simp only [List.length_replicate]; scalar_tac) := by
    apply alloc.vec.Vec.ext
    rw [vals, alloc.vec.Vec.from_val, show width.val = program.registers.val from U32.cast_Usize_val_eq _]
  simp only [Machine.new, lift, Std.bind_ok, show UScalar.cast .Usize program.registers = width from rfl,
    eq, contents, machine]

theorem initial_three {program : LinearProgram} (count : program.registers = 3#u32) :
    Machine.new program (.new _) = .ok (machine 0#u32 (vector [.Null, .Null, .Null]) (alloc.vec.Vec.new _)) := by
  have same : vector (List.replicate program.registers.val Value.Null)
      (by simp only [List.length_replicate]; scalar_tac) = vector [.Null, .Null, .Null] := by
    apply alloc.vec.Vec.ext
    simp only [alloc.vec.Vec.from_val, congrArg UScalar.val count]
    rfl
  rw [initial, same]

theorem initial_budget : StepBudget.new = .ok ⟨1000000#usize⟩ := by
  simp [StepBudget.new, LinearIntervalExtract.eval.state.MAX_STEPS]

theorem write_at {items : List Value} {bound : items.length ≤ Usize.max} (rows : alloc.vec.Vec Iteration) (pc reg : U32)
    (offset : Nat) (old new : Value)
    (present : items[offset]? = some old)
    (sum : (0#usize + UScalar.cast .Usize reg : Result Usize) = .ok (UScalar.cast .Usize reg))
    (index : reg.val = offset) :
    (machine pc (vector items bound) rows).write reg new =
      .ok (machine pc (vector (items.set offset new) (by simpa using bound)) rows) := by
  have found := index_vector items bound index present
  change Slice.index_usize (vector items bound).slice (UScalar.cast .Usize reg) = .ok old at found
  simp only [Machine.write, machine, lift, sum, Std.bind_ok, Std.uncurry_apply_pair,
    alloc.vec.Vec.index_mut, Slice.index_mut_usize, found, bind_tc_ok, pure_tc_eq,
    Slice.set, U32.cast_Usize_val_eq, index, Slice.setAtNat]
  simp [vector, alloc.vec.Vec.from]

theorem take_at {items : List Value} {bound : items.length ≤ Usize.max} (rows : alloc.vec.Vec Iteration) (pc reg : U32)
    (offset : Nat) (value : Value)
    (present : items[offset]? = some value)
    (sum : (0#usize + UScalar.cast .Usize reg : Result Usize) = .ok (UScalar.cast .Usize reg))
    (index : reg.val = offset) :
    (machine pc (vector items bound) rows).take_temp reg =
      .ok (value, machine pc (vector (items.set offset .Null) (by simpa using bound)) rows) := by
  have found := index_vector items bound index present
  change Slice.index_usize (vector items bound).slice (UScalar.cast .Usize reg) = .ok value at found
  simp only [Machine.take_temp, machine, lift, sum, Std.bind_ok, Std.uncurry_apply_pair,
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

theorem read_constant (m : Machine) (p : LinearProgram) (i : U32) (n : Number)
    (found : Index p.constants i = .ok (.Number n))
    (clone : LinearIntervalExtract.number.Number.Insts.CoreCloneClone.clone n = .ok n) :
    m.read p (.Constant i) = .ok (.Number n, m) := by
  simp only [Machine.read, lift, Std.bind_ok, found,
    LinearIntervalExtract.value.Value.Insts.CoreCloneClone.clone, clone]

theorem guard_positive (b : StepBudget) (ctx : PowerBudgetExtract.evaluation_context.EvaluationContext)
    (poll : PowerBudgetExtract.evaluation_context.EvaluationContext.is_cancelled ctx = .ok false)
    (pos : 0 < b.remaining.val) :
    ∃ after : StepBudget, b.spend_step ctx = .ok (.Ok (), after) ∧
      after.remaining.val + 1 = b.remaining.val := by
  rw [IntervalInstructions.guard b ctx false poll]
  have spec := Usize.checked_sub_bv_spec b.remaining 1#usize
  cases sub : Usize.checked_sub b.remaining 1#usize with
  | none => simp only [sub] at spec; scalar_tac
  | some left =>
    simp only [sub] at spec
    exact ⟨⟨left⟩, rfl, by scalar_tac⟩

end
end Feelite.IntervalMachine
