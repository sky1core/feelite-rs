module
public import Aeneas

@[expose] public section
namespace Feelite.MappedWords
open Aeneas Aeneas.Std

abbrev Words := core.slice.iter.IterMut U64
abbrev Indexed := core.iter.adapters.enumerate.Enumerate Words
abbrev Mapped (F : Type) := core.iter.adapters.map.Map Indexed F
abbrev Item := U64 × U64 × U64
abbrev Visit (F : Type) := F → (Usize × U64) → Result (Item × F × (U64 → U64))

structure Calls (F : Type) where
  copied : core.marker.Copy U64 → Option U64 → Result (Option U64)
  enumerate : Words → Result (Indexed × (Indexed → Words))
  map : Indexed → F → Result (Mapped F × (Mapped F → Indexed))
  intoIter : Mapped F → Result (Mapped F × (Mapped F → Mapped F))
  next : Visit F → Mapped F → Result (Option Item × Mapped F × (Mapped F → Option Item → Mapped F))

def copied (_ : core.marker.Copy U64) (o : Option U64) : Result (Option U64) := .ok o

def enumerate (it : Words) : Result (Indexed × (Indexed → Words)) := do
  let e ← core.iter.traits.iterator.Iterator.enumerate.default it
  .ok (e, fun later => later.iter)

def map {F : Type} (e : Indexed) (f : F) : Result (Mapped F × (Mapped F → Indexed)) :=
  .ok (⟨e, f⟩, fun later => later.iter)

def intoIter {F : Type} (m : Mapped F) : Result (Mapped F × (Mapped F → Mapped F)) :=
  .ok (m, id)

def next {F : Type} (visit : Visit F) (m : Mapped F) :
    Result (Option Item × Mapped F × (Mapped F → Option Item → Mapped F)) := do
  let (o, it, restore) ← core.slice.iter.IteratorIterMut.next m.iter.iter
  match o with
  | none => .ok (none, { m with iter := { m.iter with iter := it } }, fun later _ => later)
  | some x =>
    let j ← m.iter.count + 1#usize
    let (item, f, write) ← visit m.f (m.iter.count, x)
    .ok (some item, ⟨⟨it, j⟩, f⟩, fun later value =>
      { later with iter := { later.iter with
          iter := restore later.iter.iter (value.map fun t => write t.2.2) } })

def model {F : Type} : Calls F := ⟨copied, enumerate, map, intoIter, next⟩

end Feelite.MappedWords
