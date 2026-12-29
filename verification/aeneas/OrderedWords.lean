module
public import DivisionZip
public import MappedWords

@[expose] public section
namespace Feelite.OrderedWords

open Aeneas Aeneas.Std Result
open DivisionZip (Pair Source Destination)
open MappedWords (Item)

abbrev Indexed := core.iter.adapters.enumerate.Enumerate Pair
abbrev Mapped := core.iter.adapters.map.Map Indexed (Slice U64)
abbrev Visit := Slice U64 → (Usize × U64 × U64) → Result (Item × Slice U64 × (U64 → U64))
abbrev Step := Result (Option Item × Mapped × (Mapped → Option Item → Mapped))

structure Calls where
  copied : core.marker.Copy U64 → Option U64 → Result (Option U64)
  zip : Source → Slice U64 → Result (Pair × (Pair → Slice U64))
  enumerate : Pair → Result (Indexed × (Indexed → Pair))
  map : Indexed → Slice U64 → Result (Mapped × (Mapped → Indexed))
  intoIter : Mapped → Result (Mapped × (Mapped → Mapped))
  next : Visit → Mapped → Step

def zip (a : Source) (out : Slice U64) : Result (Pair × (Pair → Slice U64)) := do
  let (b, write) ← core.slice.Slice.iter_mut out
  let (p, put) ← DivisionZip.init a b
  ok (p, write ∘ put)

def enumerate (p : Pair) : Result (Indexed × (Indexed → Pair)) := do
  let e ← core.iter.traits.iterator.Iterator.enumerate.default p
  ok (e, fun later => later.iter)

def next (visit : Visit) (m : Mapped) : Step := do
  let (x, a) ← core.slice.iter.IteratorSliceIter.next m.iter.iter.fst
  match x with
  | none => ok (none, { m with iter := { m.iter with iter := ⟨a, m.iter.iter.snd⟩ } },
      fun later _ => later)
  | some v =>
    let (cell, b, put) ← core.slice.iter.IteratorIterMut.next m.iter.iter.snd
    match cell with
    | none => ok (none, { m with iter := { m.iter with iter := ⟨a, b⟩ } }, fun later _ => later)
    | some target =>
      let j ← m.iter.count + 1#usize
      let (item, f, write) ← visit m.f (m.iter.count, v, target)
      ok (some item, ⟨⟨⟨a, b⟩, j⟩, f⟩, fun later value =>
        { later with iter := { later.iter with iter := { later.iter.iter with
          snd := put later.iter.iter.snd (value.map fun t => write t.2.2) } } })

def model : Calls :=
  ⟨MappedWords.copied, zip, enumerate, fun e f => ok (⟨e, f⟩, fun later => later.iter),
    fun m => ok (m, id), next⟩

end Feelite.OrderedWords
