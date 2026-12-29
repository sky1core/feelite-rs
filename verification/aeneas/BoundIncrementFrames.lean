import BoundIncrementSpec

namespace Feelite.BoundIncrementProof

open Aeneas Aeneas.Std Result ControlFlow
open PowerPrefixMultiplySpec
open BoundIncrementSpec
open feelite_decnum.rounded_power

theorem checked {α : Type} {r : Result α} {P : α → Prop} (h : r ⦃ P ⦄) :
    ∃ x, r = .ok x ∧ P x := by
  cases r with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).1 h⟩
  | vis _ _ => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

theorem set_append_prefix {α : Type} (xs ys : List α) (i : Nat) (x : α)
    (hi : i < xs.length) :
    (xs ++ ys).set i x = xs.set i x ++ ys := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      simpa only [List.cons_append, List.set_cons_succ] using
        congrArg (List.cons a) (ih i hi')

theorem restore_val (whole pre : Digits) (n : Nat) (back : Digits → Digits)
    (hn : n ≤ whole.val.length) (hp : pre.val.length = n)
    (hb : ∀ p, (back p).val = whole.val.setSlice! 0 p.val) :
    (back pre).val = pre.val ++ whole.val.drop n := by
  have hfits : pre.val.length ≤ whole.val.length := by omega
  rw [hb, List.setSlice!, List.take_zero, List.nil_append, Nat.sub_zero,
    Nat.zero_add, Nat.min_eq_left hfits, List.take_of_length_le le_rfl, hp]

theorem set_restored_val (out pre : Digits) (tail : List U8) (i : Nat) (d : U8)
    (hout : out.val = pre.val ++ tail) (hi : i < pre.val.length) :
    (out.setAtNat i d).val = (pre.setAtNat i d).val ++ tail := by
  simpa only [Slice.setAtNat, Slice.from_val, hout] using
    set_append_prefix pre.val tail i d hi

theorem active_restored (out pre : Digits) (tail : List U8) (n : Nat)
    (hp : pre.val.length = n) (hout : out.val = pre.val ++ tail) :
    active out n = pre := by
  apply Slice.ext
  simp only [active, Slice.from_val, hout]
  rw [← hp]
  simp

theorem correct_of_prefix (before : Bound) (h : Inputs before)
    (out pre : Digits) (e : I128)
    (hp : pre.val.length = before.len.val)
    (hout : out.val = pre.val ++ before.digits.val.drop before.len.val)
    (hpositive : Positive pre)
    (hv :
      (coefficient before + 1 < 10 ^ before.len.val ∧
        value pre = coefficient before + 1 ∧ e = before.exp) ∨
      (coefficient before + 1 = 10 ^ before.len.val ∧
        value pre = 10 ^ (before.len.val - 1) ∧ e.val = before.exp.val + 1)) :
    Correct before { before with digits := out, exp := e } := by
  have hrange := h.range.2
  have hactive : active out before.len.val = pre :=
    active_restored out pre _ _ hp hout
  have hsize : out.val.length = before.digits.val.length := by
    rw [hout, List.length_append, List.length_drop, hp]
    omega
  refine ⟨rfl, hsize, ?_, ?_, ?_⟩
  · change out.val.drop before.len.val = before.digits.val.drop before.len.val
    rw [hout, ← hp]
    simp
  · change Positive (active out before.len.val)
    rw [hactive]
    exact hpositive
  · simpa only [coefficient, hactive] using hv

end Feelite.BoundIncrementProof
