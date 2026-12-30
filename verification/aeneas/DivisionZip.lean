module
public import ReverseWrite
@[expose] public section

namespace Feelite.DivisionZip

open Aeneas Aeneas.Std Result

abbrev Source := core.slice.iter.Iter U64
abbrev Destination := core.slice.iter.IterMut U64
abbrev Pair := core.iter.adapters.zip.Zip Source Destination

def init (a : Source) (b : Destination) : Result (Pair × (Pair → Destination)) :=
  ok (⟨a,b⟩, fun z => z.snd)

def next (z : Pair) :
    Result (Option (U64 × U64) × Pair × (Pair → Option (U64 × U64) → Pair)) := do
  let (x, left) ← core.slice.iter.IteratorSliceIter.next_back z.fst
  let (y, right, put) ← ReverseWrite.next z.snd
  ok (x.bind (fun w => y.map (w, ·)), ⟨left, right⟩,
      fun final cell => { final with snd := put final.snd (cell.map Prod.snd) })

end Feelite.DivisionZip
