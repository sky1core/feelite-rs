import MutableSliceZip

namespace Feelite.ZipWriteback
open Aeneas Aeneas.Std

abbrev Left := core.slice.iter.IterMut U64
abbrev Right := core.slice.iter.Iter U64
abbrev Pair := MutableSliceZip.PairIter U64
abbrev Item := U64 × U64
abbrev Back := Pair → Option Item → Pair
abbrev LeftIterator := core.iter.traits.iterator.Iterator Left U64
abbrev RightIterator := core.iter.traits.iterator.Iterator Right U64
abbrev SliceIterator := core.iter.traits.collect.IntoIterator (Slice U64) U64 Right

class Calls where
  start : LeftIterator → SliceIterator → Left → Slice U64 → Result (Pair × (Pair → Left))
  step : LeftIterator → RightIterator → Pair → Result (Option Item × Pair × Back)

abbrev right := core.iter.traits.iterator.IteratorSliceIter U64
abbrev source := SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U64

def Restores (z : Pair) (o : Option Item) (back : Back) : Prop :=
  match o with
  | none => ∀ q, back q none = q
  | some (_, x) => ∀ q w, back q (some (w,x)) =
      { q with fst := { q.fst with slice := q.fst.slice.setAtNat z.fst.i w } }

abbrev forward : LeftIterator := { next := MutableSliceZip.forwardNext }

def Visits (step : Pair → Result (Option Item × Pair × Back)) : Prop :=
  ∀ z, ∃ o t back,
    core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next forward right z =
      .ok (o, t) ∧ step z = .ok (o, t, back) ∧ Restores z o back

structure Contract (lib : Calls) (left : LeftIterator) : Prop where
  start : ∀ i s, ∃ z back,
    core.iter.traits.iterator.Iterator.zip.trait_default left source i s = .ok z ∧
    lib.start left source i s = .ok (z,back) ∧ ∀ q, back q = q.fst
  step : Visits (lib.step left right)

theorem start_eq {lib : Calls} {left : LeftIterator} (h : Contract lib left) :
    lib.start left source = MutableSliceZip.init := by
  funext i s
  obtain ⟨z, back, forward, run, restore⟩ := h.start i s
  have f : core.iter.traits.iterator.Iterator.zip.trait_default left source i s =
      .ok (⟨i, ⟨s, 0⟩⟩ : Pair) := by
    simp [core.iter.traits.iterator.Iterator.zip.trait_default,
      core.iter.traits.iterator.Iterator.zip.default,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  rw [f, Result.ok.injEq] at forward
  rw [run, ← forward, funext restore]
  simp [MutableSliceZip.init, core.slice.Slice.iter]

theorem visits : Visits MutableSliceZip.next := by
  intro z
  unfold MutableSliceZip.next core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
  by_cases l : z.fst.i < z.fst.slice.val.length
  · by_cases r : z.snd.i < z.snd.slice.val.length
      <;> simp [MutableSliceZip.forwardNext, core.slice.iter.IteratorIterMut.next,
        core.slice.iter.IteratorSliceIter.next, l, r, Restores]
  · simp [MutableSliceZip.forwardNext, core.slice.iter.IteratorIterMut.next, l, Restores]

theorem step {β : Type} {lib : Calls} {left : LeftIterator} (h : Contract lib left) (z : Pair)
    (body : Option Item × Pair × Back → Result β)
    (writes : ∀ o t back back', Restores z o back → Restores z o back' →
      body (o, t, back) = body (o, t, back')) :
    Std.bind (lib.step left right z) body = Std.bind (MutableSliceZip.next z) body := by
  obtain ⟨o, t, k, f, run, write⟩ := h.step z
  obtain ⟨o', t', k', f', run', write'⟩ := visits z
  rw [f, Result.ok.injEq] at f'
  cases f'
  rw [run, run', Std.bind_ok, Std.bind_ok]
  exact writes o t k k' write write'

theorem realizable (left : LeftIterator) : ∃ lib, Contract lib left := by
  refine ⟨⟨fun _ _ => MutableSliceZip.init, fun _ _ => MutableSliceZip.next⟩, ?_, visits⟩
  intro i s
  simp [core.iter.traits.iterator.Iterator.zip.trait_default,
    core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    MutableSliceZip.init, core.slice.Slice.iter]

end Feelite.ZipWriteback
