import ExactCombineModular

namespace Feelite.LimbOperation

open Aeneas Aeneas.Std
open RadixCombineChecked
open feelite_decnum.radix_carry

def value (op : LimbOp) (a b : List U64) : Int :=
  match op with
  | .Add => (wordsValue a : Int) + wordsValue b
  | .Subtract => (wordsValue a : Int) - wordsValue b

def Checks.selection : Prop :=
  (LimbOp.ofSub false = .Add ∧ LimbOp.ofSub true = .Subtract) ∧
  (∀ (a b : U64) (bit : Bool),
    combine_word a b bit .Add = feelite_decnum.core.num.U64.carrying_add a b bit ∧
    combine_word a b bit .Subtract = feelite_decnum.core.num.U64.borrowing_sub a b bit) ∧
  (∀ (a b : Slice U64),
    combine_equal_width a b false = combine_equal_width.byOp a b .Add ∧
    combine_equal_width a b true = combine_equal_width.byOp a b .Subtract)

def Checks.slice : Prop :=
  CarryWord feelite_decnum.core.num.U64.carrying_add →
  BorrowWord feelite_decnum.core.num.U64.borrowing_sub →
  ∀ (a b : Slice U64) (op : LimbOp), a.val.length = b.val.length →
    let z := value op a.val b.val
    let bound : Int := (radix ^ a.val.length : Nat)
    ∃ flag out, combine_equal_width.byOp a b op = .ok (flag, out) ∧
      out.val.length = a.val.length ∧ wordsValue out.val = (z % bound).toNat ∧
      (flag = false ↔ 0 ≤ z ∧ z < bound)

def Checks.array : Prop :=
  CarryWord feelite_decnum.core.num.U64.carrying_add →
  BorrowWord feelite_decnum.core.num.U64.borrowing_sub →
  ∀ (n : Usize) (a b : Array U64 n) (op : LimbOp),
    let z := value op a.val b.val
    let bound : Int := (radix ^ n.val : Nat)
    ∃ out flag, combine a b op = .ok (out, flag) ∧
      wordsValue out.val = (z % bound).toNat ∧
      (flag = false ↔ 0 ≤ z ∧ z < bound)

theorem selection : Checks.selection :=
  ⟨⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

theorem slice : Checks.slice := by
  intro add sub a b op width
  have run := repaired_modular (extractedWord_arithmetic add sub) a b width
  cases op
  · exact run false
  · exact run true

theorem array : Checks.array := by
  intro add sub n a b op
  have len : a.to_slice.val.length = n.val := by rw [Array.val_to_slice]; exact a.property
  have len' : b.to_slice.val.length = n.val := by rw [Array.val_to_slice]; exact b.property
  obtain ⟨flag, s, run, width, low, clear⟩ :=
    slice add sub a.to_slice b.to_slice op (len.trans len'.symm)
  have size := width.trans len
  refine ⟨Array.from_slice a s, flag, ?_, ?_, ?_⟩
  · unfold combine
    simp only [Array.to_slice_mut, Std.lift, Std.bind_ok]
    change Std.bind (combine_equal_width.byOp a.to_slice b.to_slice op) _ = _
    rw [run, Std.bind_ok]
    rfl
  · rw [Array.from_slice_val a s size]
    simpa only [len, Array.val_to_slice, a.property] using low
  · simpa only [len, Array.val_to_slice, a.property] using clear

#print axioms selection
#print axioms slice
#print axioms array
end Feelite.LimbOperation
