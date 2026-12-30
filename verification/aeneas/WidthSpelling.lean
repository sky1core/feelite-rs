import WidthIterator
import Mathlib.Data.List.TakeWhile

namespace Feelite.NumericWidth

open Aeneas Aeneas.Std
open ArithmeticLiteral (Numerals written Token)

noncomputable section

def fraction (rest : List U8) : List U8 :=
  match rest with
  | b :: more => if b = 46#u8 then whole more else []
  | [] => []

def remaining (xs : List U8) := xs.drop (whole xs).length

def spelling (xs : List U8) := written (whole xs) (fraction (remaining xs))

theorem numerals (xs : List U8) : Numerals (whole xs) := by
  have kept : List.takeWhile ascii (whole xs) = whole xs := List.takeWhile_idem
  intro b h
  exact of_decide_eq_true (List.takeWhile_eq_self_iff.mp kept b h)

theorem all (xs : List U8) (digits : Numerals xs) : whole xs = xs := by
  apply List.takeWhile_eq_self_iff.mpr
  intro b h
  exact decide_eq_true (digits b h)

theorem before (xs : List U8) : whole xs ++ remaining xs = xs := by
  have taken : whole xs = xs.take (whole xs).length := List.prefix_iff_eq_take.mp
    (List.takeWhile_prefix ascii)
  unfold remaining
  conv => lhs; lhs; rw [taken]
  exact List.take_append_drop _ _

theorem fractional (rest : List U8) : Numerals (fraction rest) := by
  cases rest with
  | nil => simp [fraction, Numerals]
  | cons b bs =>
    by_cases h : b = 46#u8
    · simpa [fraction, h] using numerals bs
    · simp [fraction, h, Numerals]

theorem piece (xs : List U8) : spelling xs <+: xs := by
  have decomp := before xs
  unfold spelling written
  conv => rhs; rw [← decomp]
  rw [List.prefix_append_right_inj]
  generalize remaining xs = tail
  split
  · simp
  next nonempty =>
    cases tail with
    | nil => exact (nonempty rfl).elim
    | cons b bs =>
      by_cases dot : b = 46#u8
      · subst b
        simpa [fraction, whole] using List.takeWhile_prefix (l := bs) ascii
      · simp [fraction, dot] at nonempty

theorem first (a rest : List U8) (valid : Numerals a) :
    whole (a ++ rest) = a ++ whole rest := by
  have eq := all a valid
  unfold whole at *
  rw [List.takeWhile_append, eq, ite_eq_left rfl]

theorem longest (a b tail : List U8) (left : Numerals a) (right : Numerals b) :
    (written a b).length ≤ (spelling (written a b ++ tail)).length := by
  have dot : ascii 46#u8 ≠ true := by decide
  by_cases empty : b = []
  · subst b
    have eq : written a [] = a := by simp [written]
    rw [eq]
    unfold spelling written
    rw [List.length_append, first a tail left, List.length_append]
    omega
  · have eq : written a b = a ++ (46#u8 :: b) := by simp [written, empty]
    rw [eq, List.append_assoc, List.cons_append]
    have scanned : whole (a ++ 46#u8 :: (b ++ tail)) = a := by
      rw [first _ _ left]
      simp only [whole, List.takeWhile_cons_of_neg dot, List.append_nil]
    have rest : remaining (a ++ 46#u8 :: (b ++ tail)) = 46#u8 :: (b ++ tail) := by
      rw [remaining, scanned, List.drop_left]
    have places : fraction (46#u8 :: (b ++ tail)) = b ++ whole tail := by
      simp only [fraction, ite_true, first b tail right]
    have nonempty : b ++ whole tail ≠ [] := by simp [empty]
    unfold spelling
    rw [scanned, rest, places]
    simp only [written, nonempty, ite_false, List.length_append, List.length_cons]
    omega

theorem token (xs : List U8) (raw : Str) (pos : 0 < (spelling xs).length)
    (range : raw.val = xs.take (spelling xs).length) :
    Token raw (whole xs) (fraction (remaining xs)) := by
  refine ⟨range.trans (List.prefix_iff_eq_take.mp (piece xs)).symm, numerals _, fractional _, ?_⟩
  unfold spelling written at pos
  split at pos
  next h => simp [h] at pos ⊢; exact pos
  next h => have len := List.length_pos_iff.mpr h; omega

end
end Feelite.NumericWidth
