import SlotHasherProbe

namespace Feelite.SlotHasherReturns

open Aeneas Aeneas.Std Result ControlFlow
open SlotHasherExtract SlotHasherExtract.slot_map

theorem default : ∃ hasher, (SlotHasher.Insts.CoreDefaultDefault).default = .ok hasher :=
  ⟨_, rfl⟩

theorem add (hasher : SlotHasher) (word : U64) : ∃ next, SlotHasher.add hasher word = .ok next := by
  unfold SlotHasher.add
  simp only [lift, Std.bind_ok]
  exact ⟨_, rfl⟩

theorem finish (hasher : SlotHasher) :
    ∃ hash, (SlotHasher.Insts.CoreHashHasher).finish hasher = .ok hash :=
  ⟨_, rfl⟩

private theorem loop_returns (n : Nat) :
    ∀ (iter : core.slice.iter.Iter U8) (hasher : SlotHasher), iter.slice.length - iter.i = n →
      ∃ next, SlotHasher.Insts.CoreHashHasher.write_loop iter hasher = .ok next := by
  induction n with
  | zero =>
    intro iter hasher remaining
    have stop : ¬ iter.i < iter.slice.len.val := by rw [Slice.len_val]; omega
    have stopped : SlotHasher.Insts.CoreHashHasher.write_loop.body iter hasher = .ok (done hasher) := by
      unfold SlotHasher.Insts.CoreHashHasher.write_loop.body core.slice.iter.IteratorSliceIter.next
      simp only [dite_eq_right stop, Std.bind_ok, Std.uncurry_apply_pair]
    unfold SlotHasher.Insts.CoreHashHasher.write_loop
    rw [loop.eq_1]
    simp only [stopped, Std.bind_ok]
    exact ⟨_, rfl⟩
  | succ n step =>
    intro iter hasher remaining
    have more : iter.i < iter.slice.len.val := by rw [Slice.len_val]; omega
    obtain ⟨next, added⟩ := add hasher (core.convert.num.FromU64U8.from iter.slice[iter.i])
    have stepped : SlotHasher.Insts.CoreHashHasher.write_loop.body iter hasher =
        .ok (cont ({ slice := iter.slice, i := iter.i + 1 }, next)) := by
      unfold SlotHasher.Insts.CoreHashHasher.write_loop.body core.slice.iter.IteratorSliceIter.next
      simp only [dite_eq_left more, Std.bind_ok, Std.uncurry_apply_pair, lift, added]
    unfold SlotHasher.Insts.CoreHashHasher.write_loop
    rw [loop.eq_1]
    simp only [stepped, Std.bind_ok]
    refine step { slice := iter.slice, i := iter.i + 1 } next ?_
    change iter.slice.length - (iter.i + 1) = n
    omega

theorem write (hasher : SlotHasher) (bytes : Slice U8) :
    ∃ next, (SlotHasher.Insts.CoreHashHasher).write hasher bytes = .ok next := by
  change ∃ next, SlotHasher.Insts.CoreHashHasher.write hasher bytes = .ok next
  unfold SlotHasher.Insts.CoreHashHasher.write
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, Std.bind_ok]
  exact loop_returns _ _ hasher rfl

theorem write_usize (hasher : SlotHasher) (slot : Usize) :
    ∃ next, SlotHasher.Insts.CoreHashHasher.write_usize hasher slot = .ok next := by
  unfold SlotHasher.Insts.CoreHashHasher.write_usize
  simp only [lift, Std.bind_ok]
  exact add hasher _

end Feelite.SlotHasherReturns

#print axioms Feelite.SlotHasherReturns.default
#print axioms Feelite.SlotHasherReturns.add
#print axioms Feelite.SlotHasherReturns.finish
#print axioms Feelite.SlotHasherReturns.write
#print axioms Feelite.SlotHasherReturns.write_usize
