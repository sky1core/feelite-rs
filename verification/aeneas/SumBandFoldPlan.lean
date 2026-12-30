import SumBandFoldSpec
import SumDecimalAlignmentShift

namespace Feelite.SumBandFold

open Aeneas Aeneas.Std
open SumBandFoldSpec
open SumDecimalAlignmentSpec (count)
open feelite_decnum

private theorem scratch_exists (v : wide.WideRead) (p : wide.mean.RightAlignment)
    (i : Nat) (hi : i < 2 ^ 20) (width : needed v p ≤ 4 + 6 * i) :
    ∃ work, Scratch v p work := by
  have fit : needed v p ≤ Usize.max := by
    rcases Usize.bounds_eq with h | h
    · rw [h, U32.max_eq]
      omega
    · rw [h, U64.max_eq]
      omega
  let zeros := List.replicate (needed v p) 0#u64
  refine ⟨Slice.from zeros (by simpa only [zeros, List.length_replicate] using fit), ?_⟩
  intro _
  simp only [Slice.from_val, zeros, List.length_replicate]

theorem plan : PlanStatement := by
  intro i a x v hi ahead borrowed
  let left : wide.WideRead := ⟨a.words.slice, a.exponent, a.negative⟩
  have ordered : left.words.val = [] ∨ left.exponent.val ≤ v.exponent.val := by
    change a.words.val = [] ∨ a.exponent.val ≤ v.exponent.val
    rw [borrowed.exponent]
    exact ahead.imp_right And.left
  obtain ⟨p, align, base, shift⟩ := SumDecimalAlignment.shift left v ordered
  change p.exponent = (if a.words.val = [] then v.exponent else a.exponent) at base
  have gap : p.right_shift.val ≤ 97 * i := by
    by_cases empty : a.words.val = []
    · rw [ite_eq_left empty] at base
      rw [base] at shift
      omega
    · have upper := (ahead.resolve_left empty).2
      rw [ite_eq_right empty] at base
      rw [base, borrowed.exponent] at shift
      omega
  have width : needed v p ≤ 4 + 6 * i := by
    have limbs := borrowed.length
    unfold needed count
    omega
  have deref : Aeneas.Std.alloc.vec.Vec.deref a.words = a.words.slice :=
    Slice.val_from _ _
  have read : wide.Wide.read a = .ok left := by
    simp only [wide.Wide.read, deref, left]
  have coefficient : wide.Wide.coefficient_words a = .ok a.words.slice := by
    simp only [wide.Wide.coefficient_words, deref]
  exact ⟨p, ⟨borrowed, read, coefficient, align, base, shift, gap, width⟩,
    scratch_exists v p i hi width⟩

end Feelite.SumBandFold
