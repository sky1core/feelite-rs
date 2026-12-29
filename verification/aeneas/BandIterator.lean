module
public import FoldBandProbe
@[expose] public section

namespace BandSplitExtract

open Aeneas Aeneas.Std Result

noncomputable section

abbrev core.iter.sources.once.Once (T : Type) := Option T

def once {T : Type} (x : T) : Result (core.iter.sources.once.Once T) :=
  ok (some x)

def core.iter.sources.once.Once.Insts.CoreIterTraitsIteratorIterator.next
    {T : Type} (o : core.iter.sources.once.Once T) : Result (Option T × core.iter.sources.once.Once T) :=
  ok (o, none)

abbrev core.iter.adapters.chain.Chain (A B : Type) := Option A × B

def core.iter.traits.iterator.Iterator.chain.default
    {A B Item Iter : Type} (_ : core.iter.traits.iterator.Iterator A Item)
    (into : core.iter.traits.collect.IntoIterator B Item Iter) (a : A) (b : B) :
    Result (core.iter.adapters.chain.Chain A Iter) := do
  let it ← into.into_iter b
  ok (some a, it)

def core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next
    {A B Item : Type} (left : core.iter.traits.iterator.Iterator A Item)
    (right : core.iter.traits.iterator.Iterator B Item)
    (it : core.iter.adapters.chain.Chain A B) :
    Result (Option Item × core.iter.adapters.chain.Chain A B) := do
  let tail := do
    let (y, b') ← right.next it.2
    ok (y, (none : Option A), b')
  match it.1 with
  | none => tail
  | some a =>
    let (x, a') ← left.next a
    if x.isSome then ok (x, some a', it.2) else tail

def core.option.Option.unwrap_or_default {T : Type} (d : core.default.Default T) :
    Option T → Result T
  | none => d.default
  | some x => ok x

abbrev core.slice.iter.ChunkBy (T P : Type) := Slice T × P

def core.slice.Slice.chunk_by {T F : Type} (_ : core.ops.function.FnMut F (T × T) Bool)
    (s : Slice T) (f : F) : Result (core.slice.iter.ChunkBy T F) :=
  ok (s, f)

def following {T P : Type} (test : core.ops.function.FnMut P (T × T) Bool) :
    P → T → List T → Result (Nat × P)
  | p, _, [] => ok (0, p)
  | p, x, y :: ys => do
    let (join, p') ← test.call_mut p (x, y)
    if join then
      let (n, last) ← following test p' y ys
      ok (n + 1, last)
    else ok (0, p')

def core.slice.iter.ChunkBy.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next
    {T P : Type} (test : core.ops.function.FnMut P (T × T) Bool)
    (it : core.slice.iter.ChunkBy T P) :
    Result (Option (Slice T) × core.slice.iter.ChunkBy T P) := do
  let (s, p) := it
  match s.val with
  | [] => ok (none, it)
  | x :: xs =>
    let (n, p') ← following test p x xs
    let head := Slice.from (s.val.take (n + 1)) (by
      rw [List.length_take]
      exact le_trans (min_le_right _ _) s.property)
    let rest := Slice.from (s.val.drop (n + 1)) (by
      rw [List.length_drop]
      exact le_trans (Nat.sub_le _ _) s.property)
    ok (some head, rest, p')

end

end BandSplitExtract
