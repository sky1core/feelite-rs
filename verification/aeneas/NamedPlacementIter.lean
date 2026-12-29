module
public import Aeneas

@[expose] public section
namespace Feelite.NamedPlacementIter
open Aeneas Aeneas.Std

abbrev Mapped (T F : Type) := core.iter.adapters.map.Map (core.slice.iter.IterMut T) F
abbrev Visit (T U F : Type) := F → T → Result (U × F × T)

def map {T F : Type} (it : core.slice.iter.IterMut T) (f : F) :
    Result (Mapped T F × (Mapped T F → core.slice.iter.IterMut T)) :=
  .ok (⟨it, f⟩, fun later => later.iter)

def gather {T U F : Type} (visit : Visit T U F) : Nat → Mapped T F → List U →
    Result (List U × Mapped T F)
  | 0, m, acc => .ok (acc.reverse, m)
  | fuel + 1, m, acc => do
    let (o, it, restore) ← core.slice.iter.IteratorIterMut.next m.iter
    match o with
    | none => .ok (acc.reverse, {m with iter := it})
    | some x =>
      let (value, f, written) ← visit m.f x
      gather visit fuel ⟨restore it (some written), f⟩ (value :: acc)

def collect {T U F : Type} (visit : Visit T U F) (m : Mapped T F) :
    Result (alloc.vec.Vec U × Mapped T F) := do
  let (values, rest) ← gather visit (m.iter.slice.val.length - m.iter.i) m []
  if h : values.length ≤ Usize.max then .ok (.from values h, rest)
  else .fail .panic

theorem collect_single {T U F : Type} (visit : Visit T U F) (f f' : F)
    (x x' : T) (y : U) (run : visit f x = .ok (y, f', x')) :
    collect visit ⟨⟨Slice.from [x] (by simp; scalar_tac), 0⟩, f⟩ =
      .ok (alloc.vec.Vec.from [y] (by simp; scalar_tac),
        ⟨⟨Slice.from [x'] (by simp; scalar_tac), 1⟩, f'⟩) := by
  let s : Slice T := Slice.from [x] (by simp; scalar_tac)
  let write := fun (it : core.slice.iter.IterMut T) (o : Option T) =>
    match o with
    | none => it
    | some v => {it with slice := it.slice.setAtNat 0 v}
  have next : core.slice.iter.IteratorIterMut.next ⟨s, 0⟩ =
      .ok (some x, ⟨s, 1⟩, write) := rfl
  have size : s.val.length = 1 := rfl
  change collect visit ⟨⟨s, 0⟩, f⟩ = _
  unfold collect
  simp only [size, Nat.sub_zero, gather, next, Std.bind_ok, Std.uncurry_apply_pair, run]
  have bound : 1 ≤ Usize.max := by scalar_tac
  simp [write, Slice.setAtNat, s, bound]

end Feelite.NamedPlacementIter
