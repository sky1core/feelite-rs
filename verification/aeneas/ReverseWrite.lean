module
public import Aeneas
@[expose] public section

namespace Feelite.ReverseWrite

open Aeneas Aeneas.Std

abbrev Cursor := core.slice.iter.IterMut

def flip {T : Type _} (it : Cursor T) : Cursor T :=
  ⟨Slice.from it.slice.val.reverse (by rw [List.length_reverse]; exact it.slice.property), it.i⟩

def next {T : Type _} (it : Cursor T) :
    Result (Option T × Cursor T × (Cursor T → Option T → Cursor T)) := do
  let (cell, tail, update) ← core.slice.iter.IteratorIterMut.next (flip it)
  .ok (cell, flip tail, fun final x => flip (update (flip final) x))

end Feelite.ReverseWrite
