import SeparateTraversal
import MutableSliceZip
import Batteries.Tactic.OpenPrivate

namespace Feelite.DivisionZipAgreement

open Aeneas Aeneas.Std Result
open DivisionZip (Pair Source Destination)
open private put from SeparateTraversal
open private update from WordDivisionTraversal

noncomputable section

private def writeIter : core.iter.traits.iterator.Iterator Destination U64 where
  next := MutableSliceZip.forwardNext

private def readIter : core.iter.traits.iterator.Iterator (core.iter.adapters.rev.Rev Source) U64 where
  next := core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
    { iteratorInst := core.iter.traits.iterator.IteratorSliceIter U64
      next_back := core.slice.iter.IteratorSliceIter.next_back }

private abbrev Forward :=
  core.iter.adapters.zip.Zip (core.iter.adapters.rev.Rev Source) Destination

private def view (z : Pair) : Forward := ⟨⟨z.fst⟩, ReverseWrite.flip z.snd⟩

private def advance (z : Pair) :=
  core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next readIter writeIter (view z)

theorem init (a : Source) (b : Destination) :
    (do
      let (z, _) ← DivisionZip.init a b
      ok z) = core.iter.traits.iterator.Iterator.zip.trait_default
        (core.iter.traits.iterator.IteratorSliceIter U64)
        (core.iter.traits.collect.IntoIterator.Blanket writeIter) a b := by
  simp only [DivisionZip.init, Std.bind_ok, Std.uncurry_apply_pair,
    core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter]

private theorem reverseWrite (b : Destination) :
    (do
      let (y, tail, _) ← ReverseWrite.next b
      ok (y, ReverseWrite.flip tail)) =
    MutableSliceZip.forwardNext (ReverseWrite.flip b) := by
  unfold ReverseWrite.next MutableSliceZip.forwardNext
  rw [Std.bind_assoc]
  congr 1
  funext ⟨y, tail, back⟩
  simp only [Std.uncurry_apply_pair, Std.bind_ok, WordDivisionTraversal.flip_twice]

private theorem reverseRead (it : Source) :
    readIter.next ⟨it⟩ =
      (do
        let (x, left) ← core.slice.iter.IteratorSliceIter.next_back it
        ok (x, (⟨left⟩ : core.iter.adapters.rev.Rev Source))) := by
  rfl

theorem step (it : Source) (a : Slice U64) (low before after : List U64) (w old : U64)
    (source : it.slice.val = low ++ [w]) (zero : it.i = 0)
    (dest : a.val = before ++ old :: after) :
    ∃ left, DivisionZip.next ⟨it, ⟨a, after.length⟩⟩ =
        .ok (some (w, old), ⟨left, ⟨a, after.length + 1⟩⟩, put after.length) ∧
      advance ⟨it, ⟨a, after.length⟩⟩ =
        .ok (some (w, old), view ⟨left, ⟨a, after.length + 1⟩⟩) ∧
      left.slice.val = low ∧ left.i = 0 := by
  obtain ⟨left, call, value, next⟩ := SeparateTraversal.read it low w source zero
  have right := WordDivisionTraversal.step a before after old dest
  refine ⟨left, ?_, ?_, value, next⟩
  · rw [DivisionZip.next]
    simp only [call, Std.bind_ok, right]
    rfl
  · simp only [advance, view, core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
      reverseRead, call, Std.bind_ok, Std.uncurry_apply_pair, writeIter, ← reverseWrite, right]

theorem stop (it : Source) (a : Slice U64) (empty : it.slice.val = []) :
    DivisionZip.next ⟨it, ⟨a, a.val.length⟩⟩ =
      .ok (none, ⟨it, ⟨a, a.val.length⟩⟩, fun z _ => z) ∧
    advance ⟨it, ⟨a, a.val.length⟩⟩ = .ok (none, view ⟨it, ⟨a, a.val.length⟩⟩) := by
  refine ⟨SeparateTraversal.stop it a empty, ?_⟩
  have done : ¬ it.i < it.slice.val.length := by simp [empty]
  simp only [advance, view, core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    reverseRead, core.slice.iter.IteratorSliceIter.next_back, dite_eq_right done,
    Std.bind_ok, Std.uncurry_apply_pair]

def follows : List (U64 × U64) → Pair → Prop
  | [], z =>
    DivisionZip.next z = .ok (none, z, fun final _ => final) ∧
    advance z = .ok (none, view z)
  | (w, old) :: rest, z =>
    ∃ tail write, DivisionZip.next z = .ok (some (w, old), tail, write) ∧
      advance z = .ok (some (w, old), view tail) ∧
      z.fst.slice.val.length = rest.length + 1 ∧
      z.snd.slice.val.length = rest.length + 1 + z.snd.i ∧
      (∀ (final : Pair) (low high : List U64) (q : U64),
        high.length = z.snd.i →
        final.snd.slice.val = low ++ old :: high →
        (write final (some (w, q))).fst = final.fst ∧
        (write final (some (w, q))).snd.slice.val = low ++ q :: high) ∧
      follows rest tail

theorem paired (it : Source) (a : Slice U64) (before after : List U64)
    (zero : it.i = 0) (dest : a.val = before ++ after)
    (size : it.slice.val.length = before.length) :
    follows (it.slice.val.zip before).reverse ⟨it, ⟨a, after.length⟩⟩ := by
  generalize source : it.slice.val = words at *
  induction words using List.reverseRecOn generalizing it before after with
  | nil =>
    have eq : before = [] := List.length_eq_zero_iff.mp size.symm
    subst before
    simp only [List.nil_append] at dest
    subst after
    simp only [List.zip_nil_left, List.reverse_nil, follows]
    exact stop it a source
  | append_singleton low w ih =>
    cases before using List.reverseRecOn with
    | nil => simp at size
    | append_singleton before old =>
      simp only [List.length_append, List.length_singleton, Nat.add_left_inj] at size
      simp only [List.append_assoc, List.singleton_append] at dest
      obtain ⟨left, actual, forward, value, cursor⟩ := step it a low before after w old source zero dest
      rw [List.zip_append size, List.reverse_append]
      change follows ((w,old) :: (low.zip before).reverse) _
      rw [follows]
      refine ⟨_, _, actual, forward, ?_, ?_, ?_, ih left before (old :: after) cursor dest value size⟩
      · simp [source, List.length_zip, size]
      · simp only [dest, List.length_append, List.length_cons, List.length_reverse, List.length_zip, size, min_self]
        omega
      intro final lo hi q len current
      refine ⟨rfl, ?_⟩
      change (update after.length final.snd (some q)).slice.val = _
      change hi.length = after.length at len
      rw [← len, WordDivisionTraversal.write final.snd lo hi old q current]

open private checked from WordDivisionModel
open SeparateDivision (div_word div_word_loop)

theorem traversal (a out : Slice U64) (fit : a.val.length ≤ out.val.length) :
    ∃ (z : Pair) (restore : Pair → Slice U64),
      follows (a.val.zip (out.val.take a.val.length)).reverse z ∧
      (∀ final : Pair, final.snd.slice.val.length = a.val.length →
        (restore final).val = final.snd.slice.val ++ out.val.drop a.val.length) ∧
      (∀ d : U64, div_word a d out = (do
        let (r, final) ← div_word_loop z (fun u => u) d 0#u64
        ok (r, restore final))) := by
  have le : a.len ≤ out.length := by
    rw [Slice.len_val]
    exact fit
  obtain ⟨⟨s, putBack⟩, call, slice, len, store⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := a.len } out le)
  rw [List.slice_zero_j, Slice.len_val] at slice
  change s.val.length = a.len.val at len
  rw [Slice.len_val] at len
  refine ⟨⟨⟨a, 0⟩, ⟨s, 0⟩⟩, fun t => putBack t.snd.slice, ?_, ?_, ?_⟩
  · rw [← slice]
    exact paired ⟨a,0⟩ s s.val [] rfl (by simp) len.symm
  · intro final width
    rw [store]
    unfold List.setSlice!
    simp only [List.take_zero, List.nil_append, Nat.sub_zero, Nat.zero_add, width, min_eq_left fit]
    rw [← width, List.take_length]
  · intro d
    simp only [div_word, core.slice.Slice.iter, Slice.index_mut_SliceIndexRangeToUsizeSliceInst,
      call, core.slice.Slice.iter_mut, DivisionZip.init, Std.uncurry_apply_pair, Std.bind_ok]

end
end Feelite.DivisionZipAgreement

#print axioms Feelite.DivisionZipAgreement.init
#print axioms Feelite.DivisionZipAgreement.step
#print axioms Feelite.DivisionZipAgreement.stop
#print axioms Feelite.DivisionZipAgreement.paired
#print axioms Feelite.DivisionZipAgreement.traversal
