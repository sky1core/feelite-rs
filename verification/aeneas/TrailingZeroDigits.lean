import SliceSearch

namespace Feelite.TrailingZeroDigits

open Aeneas Aeneas.Std

noncomputable section

def trimZeros (bytes : List U8) : Nat := (bytes.reverse.takeWhile (· == 48#u8)).length

theorem trimZeros_le (bytes : List U8) : trimZeros bytes ≤ bytes.length := by
  simpa only [trimZeros, List.length_reverse] using
    (List.takeWhile_prefix (l := bytes.reverse) (· == 48#u8)).length_le

def rightmost (s : Slice U8) : Option Usize :=
  if h : trimZeros s.val < s.val.length then
    some (Usize.ofNatCore (s.val.length - trimZeros s.val - 1) (by
      have := s.property
      scalar_tac))
  else none

theorem position (s : Slice U8) {i} (h : SliceSearch.Last (· != 48#u8) s.val i) :
    i = rightmost s := by
  have zeros : trimZeros s.val = SliceSearch.trailing (· != 48#u8) s.val := by
    simp only [trimZeros, SliceSearch.trailing, bne, Bool.not_not]
  unfold rightmost
  cases i with
  | none =>
    have := h.trailing_none
    rw [dite_eq_right (by omega)]
  | some i =>
    have := h.trailing_some
    rw [dite_eq_left (by omega)]
    apply congrArg some
    apply UScalar.eq_of_val_eq
    change i.val = s.val.length - trimZeros s.val - 1
    omega

def rightmostModel (it : core.slice.iter.Iter U8) :
    Result (Option Usize × core.slice.iter.Iter U8) :=
  let pos := rightmost it.slice
  let rest := it.slice.val.take (pos.map (·.val) |>.getD 0)
  .ok (pos, ⟨Slice.from rest (by
    have h := it.slice.property
    have := List.length_take_le' (pos.map (·.val) |>.getD 0) it.slice.val
    exact le_trans this h), it.i⟩)

end

end Feelite.TrailingZeroDigits

#print axioms Feelite.TrailingZeroDigits.position
