module
public import Aeneas
@[expose] public section
namespace Feelite.MutableSliceZip
open Aeneas Aeneas.Std Result
universe u

abbrev PairIter (T : Type u) :=
  core.iter.adapters.zip.Zip (core.slice.iter.IterMut T) (core.slice.iter.Iter T)

def forwardNext {T : Type u} (it : core.slice.iter.IterMut T) :
    Result (Option T × core.slice.iter.IterMut T) := do
  let (item, next, _) ← core.slice.iter.IteratorIterMut.next it
  ok (item, next)

def init (left : core.slice.iter.IterMut T) (right : Slice T) :
    Result (PairIter T × (PairIter T → core.slice.iter.IterMut T)) := do
  let rhs ← core.slice.Slice.iter right
  .ok (⟨left,rhs⟩, fun iter => iter.fst)

def next (z : PairIter T) :
    Result ((Option (T × T)) × PairIter T × (PairIter T → Option (T × T) → PairIter T)) := do
  let (oa, a, update) ← core.slice.iter.IteratorIterMut.next z.fst
  match oa with
  | none => .ok (none, ⟨a, z.snd⟩, fun final _ => final)
  | some v => do
    let (ob, b) ← core.slice.iter.IteratorSliceIter.next z.snd
    match ob with
    | none => .ok (none, ⟨a, b⟩, fun final _ => final)
    | some w =>
      .ok (some (v,w), ⟨a,b⟩, fun final value =>
        match value with
        | none => final
        | some pair => { final with fst := update final.fst (some pair.1) })
end Feelite.MutableSliceZip
