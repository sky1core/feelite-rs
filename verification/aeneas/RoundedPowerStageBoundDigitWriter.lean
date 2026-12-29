import RoundedPowerDriverSpec
import Mathlib.Data.Nat.Digits.Lemmas

namespace Feelite.RoundedPowerStageBoundDigitWriter

open Aeneas.Std
open Feelite.PublicClassificationSpec (coefficientValue)

abbrev CoefficientDigitsFn := feelite.feelite_decnum.Uint256 → Array U8 78#usize → Result (Usize × Array U8 78#usize)

def lowDigits (word : Nat) : Nat → List Nat
  | 0 => []
  | width + 1 => word % 10 :: lowDigits (word / 10) width

def topDigits (top : Nat) : List Nat :=
  top % 10 :: if top / 10 = 0 then [] else topDigits (top / 10)
termination_by top
decreasing_by omega

def writerDigits (top : Nat) : List Nat → List Nat
  | [] => topDigits top
  | word :: rest => lowDigits word 19 ++ writerDigits top rest

inductive Split : Nat → List Nat → Nat → Prop where
  | done (top : Nat) : Split top [] top
  | step {n word q top rest} (large : 10^19 ≤ n)
      (division : n = q * 10^19 + word) (remainder : word < 10^19)
      (tail : Split q rest top) : Split n (word :: rest) top

private theorem low_eq (width word q : Nat) (hw : word < 10^width) (hq : 0 < q) :
    Nat.digits 10 (word + 10^width * q) = lowDigits word width ++ Nat.digits 10 q := by
  induction width generalizing word with
  | zero =>
    have : word = 0 := by simpa using hw
    simp [this, lowDigits]
  | succ k ih =>
    rw [pow_succ'] at hw ⊢
    have smaller : word / 10 < 10^k := by omega
    have step : word + 10 * 10^k * q = word % 10 + 10 * (word / 10 + 10^k * q) := by
      rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc, Nat.mod_add_div]
    rw [step, Nat.digits_add 10 (by decide) _ _ (by omega)
      (Or.inr (by have := Nat.mul_pos (by positivity : 0 < 10^k) hq; omega)),
      ih _ smaller, lowDigits, List.cons_append]

private theorem top_eq (top : Nat) (ht : 0 < top) :
    topDigits top = Nat.digits 10 top := by
  rw [topDigits, Nat.digits_def' (by decide) ht]
  split
  · rename_i h
    rw [h, Nat.digits_zero]
  · rw [top_eq _ (by omega)]
termination_by top
decreasing_by omega

theorem split_digits {n top : Nat} {blocks : List Nat} (h : Split n blocks top) :
    writerDigits top blocks = if n = 0 then [0] else Nat.digits 10 n := by
  induction h with
  | done top =>
    rw [writerDigits]
    split
    · subst top; rw [topDigits]; rfl
    · exact top_eq top (by omega)
  | @step n word q top rest large div rem _ ih =>
    have pos : 0 < q := by omega
    rw [Nat.add_comm, Nat.mul_comm] at div
    rw [writerDigits, ih, ite_eq_right (Nat.ne_of_gt pos), ite_eq_right (by omega),
      div, low_eq _ _ _ rem pos]

def WriterResult (f : CoefficientDigitsFn) : Prop :=
  ∀ (coefficient : feelite.feelite_decnum.Uint256) (buffer : Array U8 78#usize), ∃ first updated blocks top,
    f coefficient buffer = .ok (first, updated) ∧
    Split (coefficientValue coefficient) blocks top ∧
    first.val + (writerDigits top blocks).length = 78 ∧
    updated.val.take first.val = buffer.val.take first.val ∧
    (updated.val.drop first.val).map (fun b => b.val) =
      (writerDigits top blocks).reverse.map (fun d => 48 + d)


theorem writer_nonzero {f : CoefficientDigitsFn} (hw : WriterResult f)
    (coefficient : feelite.feelite_decnum.Uint256) (buffer : Array U8 78#usize)
    (positive : 0 < coefficientValue coefficient) :
    ∃ first updated,
      f coefficient buffer = .ok (first, updated) ∧
      first.val + (updated.val.drop first.val).length = 78 ∧
      (updated.val.drop first.val).map (·.val) =
        (Nat.digits 10 (coefficientValue coefficient)).reverse.map (48 + ·) := by
  obtain ⟨i, out, _, _, h, hsplit, hlen, _, hdata⟩ := hw coefficient buffer
  have hdigits := split_digits hsplit
  rw [ite_eq_right (Nat.ne_of_gt positive)] at hdigits
  have lengths := congrArg List.length hdata
  simp only [List.length_map, List.length_reverse] at lengths
  exact ⟨i, out, h, by omega, by simpa only [hdigits] using hdata⟩

end Feelite.RoundedPowerStageBoundDigitWriter
