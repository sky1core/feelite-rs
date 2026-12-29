import AggregateCallDispatch
import DivisionProof

namespace Feelite.SumArguments

open Aeneas Aeneas.Std
open StackExtract.value (Kinds ValueKind)

noncomputable section

private theorem position (kind : ValueKind) (k : Isize) (i result : U8)
    (tag : read_discriminant kind = k) (bit : IScalar.hcast .U8 k = i)
    (bound : i.val < 8) (shift : result.bv = (1#u8).bv <<< i.val) :
    Kinds.of kind = .ok result := by
  simp only [Kinds.of, lift, tag, bit, Std.bind_ok]
  obtain ⟨v, hv, _, h⟩ := DivisionProof.checked (U8.ShiftLeft_spec 1#u8 i bound)
  rw [hv, Std.bind_ok]
  congr 1
  exact (U8.eq_equiv_bv_eq _ _).mpr (h.trans shift.symm)

theorem null_mask : Kinds.of .Null = .ok 1#u8 := by
  apply position _ 0#isize 0#u8 _ rfl _ (by decide) rfl
  apply UScalar.eq_of_val_eq
  rw [IScalar.hcast_val_eq]
  simp

theorem boolean_mask : Kinds.of .Boolean = .ok 2#u8 := by
  apply position _ 1#isize 1#u8 _ rfl _ (by decide) rfl
  apply UScalar.eq_of_val_eq
  rw [IScalar.hcast_val_eq]
  simp

theorem number_mask : Kinds.of .Number = .ok 4#u8 := by
  apply position _ 2#isize 2#u8 _ rfl _ (by decide) rfl
  apply UScalar.eq_of_val_eq
  rw [IScalar.hcast_val_eq]
  simp

theorem string_mask : Kinds.of .String = .ok 8#u8 := by
  apply position _ 3#isize 3#u8 _ rfl _ (by decide) rfl
  apply UScalar.eq_of_val_eq
  rw [IScalar.hcast_val_eq]
  simp

theorem list_mask : Kinds.of .List = .ok 16#u8 := by
  apply position _ 4#isize 4#u8 _ rfl _ (by decide) rfl
  apply UScalar.eq_of_val_eq
  rw [IScalar.hcast_val_eq]
  simp

theorem context_mask : Kinds.of .Context = .ok 32#u8 := by
  apply position _ 5#isize 5#u8 _ rfl _ (by decide) rfl
  apply UScalar.eq_of_val_eq
  rw [IScalar.hcast_val_eq]
  simp

theorem function_mask : Kinds.of .Function = .ok 64#u8 := by
  apply position _ 6#isize 6#u8 _ rfl _ (by decide) rfl
  apply UScalar.eq_of_val_eq
  rw [IScalar.hcast_val_eq]
  simp

end
end Feelite.SumArguments
