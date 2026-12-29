import NumberContractDefinitions
import NumberCompareTarget

namespace Feelite.NumberCmp
private def signedOrdering : Ordering → Int
  | .lt => -1
  | .eq => 0
  | .gt => 1

private theorem signedOrdering_compare (a b : Nat) :
    signedOrdering (compare a b) = Int.sign ((a : Int) - (b : Int)) := by
  cases h : compare a b with
  | lt =>
    have hh := Nat.compare_eq_lt.mp h
    exact (Int.sign_eq_neg_one_of_neg (by omega)).symm
  | eq =>
    have hh := Nat.compare_eq_eq.mp h
    subst b
    simp [signedOrdering]
  | gt =>
    have hh := Nat.compare_eq_gt.mp h
    exact (Int.sign_eq_one_of_pos (by omega)).symm


open Aeneas Aeneas.Std

abbrev Word256 := feelite.feelite_decnum.Uint256

private def reversedU64Iterator :
    core.iter.traits.iterator.Iterator (Feelite.IteratorOrder.Reversed U64) U64 :=
  feelite.core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator
    (feelite.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U64)

private def words (v : Word256) : List U64 :=
  (v : Array U64 4#usize).val

def magnitude (v : Word256) : Nat := Feelite.IteratorOrder.wordsValue (words v)

private theorem word_length (v : Word256) : (words v).length = 4 := by
  exact (v : Array U64 4#usize).property

private def i8Ordering : Ordering → I8
  | .lt => (-1)#i8
  | .eq => 0#i8
  | .gt => 1#i8

private theorem cmp_mag_ordering (hCmp : IteratorCmpBoundary.{0,0,0,0})
    (hOrd : ReferenceOrdBoundary.{0}) (a b : Word256) :
    feelite.feelite_decnum.Uint256.cmp_mag a b =
      Result.ok (i8Ordering (compare (magnitude a) (magnitude b))) := by
  have h := Feelite.IteratorOrder.reversedWordsValue @feelite.core.iter.traits.iterator.Iterator.cmp.default
    hCmp reversedU64Iterator (fun _ => rfl) (feelite.Shared0A.Insts.CoreCmpOrd core.cmp.OrdU64)
    (hOrd core.cmp.OrdU64) ⟨Array.to_slice (a : Array U64 4#usize), 0⟩
    ⟨Array.to_slice (b : Array U64 4#usize), 0⟩ rfl rfl
    (by simp only [Array.val_to_slice]; exact (word_length a).trans (word_length b).symm)
  simp only [Array.val_to_slice] at h
  change _ = Result.ok (compare (magnitude a) (magnitude b)) at h
  simp only [feelite.feelite_decnum.Uint256.cmp_mag, Aeneas.Std.lift, Aeneas.Std.bind_ok,
    feelite.feelite_decnum.payload.compare_equal_width,
    core.slice.Slice.iter, core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default]
  change (do
    let o ← feelite.core.iter.traits.iterator.Iterator.cmp.default
      reversedU64Iterator
      (core.iter.traits.collect.IntoIterator.Blanket reversedU64Iterator)
      (feelite.Shared0A.Insts.CoreCmpOrd core.cmp.OrdU64)
      ⟨⟨Array.to_slice (a : Array U64 4#usize), 0⟩⟩
      ⟨⟨Array.to_slice (b : Array U64 4#usize), 0⟩⟩
    match o with
    | .lt => Result.ok (-1)#i8
    | .eq => Result.ok 0#i8
    | .gt => Result.ok 1#i8)
     = Result.ok (i8Ordering (compare (magnitude a) (magnitude b)))
  rw [h, Aeneas.Std.bind_ok]
  cases compare (magnitude a) (magnitude b) <;> rfl

/-- Actual product body; total on all pairs of four U64 words, subject only to
    the two general opaque standard-library contracts P1 and P2. -/
theorem cmp_mag_sign (hCmp : IteratorCmpBoundary.{0,0,0,0})
    (hOrd : ReferenceOrdBoundary.{0}) (a b : Word256) :
    ∃ out : I8, feelite.feelite_decnum.Uint256.cmp_mag a b = Result.ok out ∧
      out.val = Int.sign ((magnitude a : Int) - (magnitude b : Int)) := by
  refine ⟨_, cmp_mag_ordering hCmp hOrd a b, ?_⟩
  rw [← signedOrdering_compare]
  cases compare (magnitude a) (magnitude b) <;> decide

theorem magnitude_eq_target (v : Word256) :
    magnitude v = NumberCompareTarget.coefficientValue v.val :=
  rfl

end Feelite.NumberCmp

#print axioms Feelite.NumberCmp.cmp_mag_sign
#print axioms Feelite.NumberCmp.magnitude_eq_target
