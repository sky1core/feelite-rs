import InputLookup

namespace Feelite.OrderedSlot

theorem index_compare {A : Type _} (bytes : A → List Nat) (xs : List A)
    (sorted : xs.Pairwise (fun a b => compare (bytes a) (bytes b) = .lt))
    (needle : List Nat) {mid slot : Nat} {a key : A}
    (atMid : xs[mid]? = some a) (atSlot : xs[slot]? = some key)
    (target : bytes key = needle) :
    compare (bytes a) needle = compare mid slot := by
  obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.mp atMid
  obtain ⟨hs, rfl⟩ := List.getElem?_eq_some_iff.mp atSlot
  rw [← target]
  rcases Nat.lt_trichotomy mid slot with lt | eq | gt
  · rw [List.pairwise_iff_getElem.mp sorted mid slot hm hs lt, Nat.compare_eq_lt.mpr lt]
  · subst slot
    rw [Std.ReflOrd.compare_self, Nat.compare_eq_eq.mpr rfl]
  · have hrev := List.pairwise_iff_getElem.mp sorted slot mid hs hm gt
    calc
      compare (bytes xs[mid]) (bytes xs[slot]) =
          (compare (bytes xs[slot]) (bytes xs[mid])).swap :=
        Std.OrientedOrd.eq_swap
      _ = .gt := by rw [hrev]; rfl
      _ = compare mid slot := (Nat.compare_eq_gt.mpr gt).symm

end Feelite.OrderedSlot

namespace Feelite.PrepareInput

open Aeneas Aeneas.Std Result
open PrepareInputExtract

theorem compare_at_index {view : alloc.rcs.arc.Arc Str → Str} {names : Names}
    (sorted : SortedNames view names) (raw : Str) (slot : Usize)
    {key : alloc.rcs.arc.Arc Str}
    (atSlot : names.val[slot.val]? = some key) (same : ExactName (view key) raw)
    (mid : Usize) (hm : mid.val < names.val.length) :
    compareBytes (view names.val[mid.val]) raw = compare mid.val slot.val := by
  have atMid : names.val[mid.val]? = some names.val[mid.val] :=
    List.getElem?_eq_some_iff.mpr ⟨hm, rfl⟩
  have eqBytes : rawBytes (view key) = rawBytes raw := same
  exact Feelite.OrderedSlot.index_compare
    (fun a : alloc.rcs.arc.Arc Str => (rawBytes (view a)).map UScalar.val)
    names.val sorted ((rawBytes raw).map UScalar.val)
    atMid atSlot (congrArg (List.map UScalar.val) eqBytes)

end Feelite.PrepareInput
