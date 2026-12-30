import Aeneas
import PowerDigitsProbe

namespace Feelite.PowerDigitZip

open Aeneas Aeneas.Std Result
open PowerDigits.feelite_decnum

abbrev Left := core.slice.iter.IterMut U8
abbrev Right := core.iter.adapters.rev.Rev (core.slice.iter.Iter U8)
abbrev Pair := core.iter.adapters.zip.Zip Left Right

def init (a : Left) (b : Right) : Result (Pair × (Pair → Left)) :=
  ok (⟨a,b⟩, fun z => z.fst)

def next (z : Pair) :
    Result (Option (U8 × U8) × Pair × (Pair → Option (U8 × U8) → Pair)) := do
  let (oa, a, update) ← core.slice.iter.IteratorIterMut.next z.fst
  match oa with
  | none => ok (none, ⟨a, z.snd⟩, fun final _ => final)
  | some v => do
    let (ob, b) ← core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U8) z.snd
    match ob with
    | none => ok (none, ⟨a, b⟩, fun final _ => final)
    | some w =>
      ok (some (v,w), ⟨a,b⟩, fun final value =>
        match value with
        | none => final
        | some pair => { final with fst := update final.fst (some pair.1) })

end Feelite.PowerDigitZip
