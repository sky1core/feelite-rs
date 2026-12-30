import OrderingInstructions
import NumberInputs

namespace Feelite.OrderingEvaluation

open Aeneas Aeneas.Std
open OperandCall.value (Value)
open LinearOrderingExtract.eval.linear (LinearProgram)
open LinearOrderingExtract.eval.source_eval (Machine)

noncomputable section

def registersAt (pc : U32) (values : List Value) (bound : values.length ≤ Usize.max) : Machine :=
  { registers := alloc.vec.Vec.from values bound
    base := 0#usize
    pc
    returns := alloc.vec.Vec.new _
    iterations := alloc.vec.Vec.new _
    filters := alloc.vec.Vec.new _
    index_receivers := alloc.vec.Vec.new _
    collections := alloc.vec.Vec.new _ }

theorem new_registers (p : LinearProgram) {values : List Value} {bound : values.length ≤ Usize.max}
    (shape : List.replicate p.registers.val Value.Null = values) :
    Machine.new p (.new _) = .ok (registersAt 0#u32 values bound) := by
  have copied : LinearOrderingExtract.value.Value.Insts.CoreCloneClone.clone .Null = .ok .Null := rfl
  obtain ⟨regs, made, contents, _⟩ := NumberInputs.checked (NumberInputs.filled
    LinearOrderingExtract.value.Value.Insts.CoreCloneClone .Null (UScalar.cast .Usize p.registers) copied)
  have same : regs = (registersAt 0#u32 values bound).registers := by
    apply alloc.vec.Vec.ext
    rw [contents, U32.cast_Usize_val_eq, shape]
    exact (alloc.vec.Vec.from_val _ _).symm
  simp only [Machine.new, lift, Std.bind_ok, made, same]
  rfl

theorem vector_index {T : Type} {xs : List T} {bound : xs.length ≤ Usize.max}
    {ix : U32} {v : T} (atIndex : xs[ix.val]? = some v) :
    readIndex (alloc.vec.Vec.from xs bound) ix = .ok v := by
  change Slice.index_usize (alloc.vec.Vec.from xs bound).slice (UScalar.cast .Usize ix) = _
  rw [Slice.index_usize, Slice.getElem?_Usize_eq]
  change (match (alloc.vec.Vec.from xs bound).val[(UScalar.cast .Usize ix).val]? with
    | none => Result.fail .arrayOutOfBounds | some v => Result.ok v) = _
  rw [alloc.vec.Vec.from_val, U32.cast_Usize_val_eq, atIndex]

private theorem address (ix : U32) :
    (0#usize + UScalar.cast .Usize ix : Result Usize) = .ok (UScalar.cast .Usize ix) := by
  obtain ⟨r, result, val⟩ := NumberInputs.checked
    (Usize.add_spec (x := 0#usize) (y := UScalar.cast .Usize ix) (by scalar_tac))
  rw [result, show r = UScalar.cast .Usize ix by apply UScalar.eq_of_val_eq; scalar_tac]

private theorem register_index {xs : List Value} {bound : xs.length ≤ Usize.max}
    {ix : U32} {v : Value} (atIndex : xs[ix.val]? = some v) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Value)
      (alloc.vec.Vec.from xs bound) (UScalar.cast .Usize ix) =
      .ok (v, fun x => alloc.vec.Vec.from (xs.set ix.val x) (by simpa only [List.length_set] using bound)) := by
  have found : Slice.index_usize (alloc.vec.Vec.from xs bound).slice (UScalar.cast .Usize ix) = .ok v :=
    vector_index atIndex
  simp only [alloc.vec.Vec.index_mut, Slice.index_mut_usize, found, bind_tc_ok, pure_tc_eq]
  congr 1
  apply congrArg (Prod.mk v)
  funext x
  apply alloc.vec.Vec.ext
  change ((alloc.vec.Vec.from xs bound).slice.set (UScalar.cast .Usize ix) x).val = _
  rw [Slice.set_val_eq, U32.cast_Usize_val_eq]
  change (alloc.vec.Vec.from xs bound).val.set ix.val x = _
  simp only [alloc.vec.Vec.from_val]

theorem put_register {xs ys : List Value} {bound : xs.length ≤ Usize.max} {next : ys.length ≤ Usize.max}
    {ix pc : U32} {old : Value} (v : Value) (atIndex : xs[ix.val]? = some old)
    (contents : xs.set ix.val v = ys) :
    Machine.write (registersAt pc xs bound) ix v = .ok (registersAt pc ys next) := by
  subst ys
  simp only [Machine.write, registersAt, lift, address, register_index atIndex, Std.bind_ok,
    Std.uncurry_apply_pair]

theorem take_register {xs ys : List Value} {bound : xs.length ≤ Usize.max} {next : ys.length ≤ Usize.max}
    {ix pc : U32} {v : Value} (atIndex : xs[ix.val]? = some v) (contents : xs.set ix.val .Null = ys) :
    Machine.take_temp (registersAt pc xs bound) ix = .ok (v, registersAt pc ys next) := by
  subst ys
  simp only [Machine.take_temp, registersAt, lift, address, register_index atIndex,
    Std.bind_ok, Std.uncurry_apply_pair, core.mem.replace]

theorem read_register {xs ys : List Value} {bound : xs.length ≤ Usize.max} {next : ys.length ≤ Usize.max}
    (p : LinearProgram) {ix pc : U32} {v : Value} (atIndex : xs[ix.val]? = some v)
    (contents : xs.set ix.val .Null = ys) :
    Machine.read (registersAt pc xs bound) p (.Temp ix) = .ok (v, registersAt pc ys next) :=
  take_register atIndex contents

end
end Feelite.OrderingEvaluation
