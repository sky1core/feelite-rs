import SeparateDivisionProbe
import WordDivisionTraversal
import Batteries.Tactic.OpenPrivate

namespace Feelite.SeparateTraversal

open Aeneas Aeneas.Std Result ControlFlow
open SeparateDivision (div_word div_word_loop)
open DivisionZip (Source Pair)
open WordDivisionModel
open private checked limb_correct divideWords_correct from WordDivisionModel
open private update from WordDivisionTraversal

theorem read (it : Source) (low : List U64) (w : U64)
    (source : it.slice.val = low ++ [w]) (zero : it.i = 0) :
    ∃ left, core.slice.iter.IteratorSliceIter.next_back it = .ok (some w, left) ∧
      left.slice.val = low ∧ left.i = 0 := by
  have lt : it.i < it.slice.val.length := by simp [zero, source]
  obtain ⟨⟨x, left⟩, run, last, rest, i⟩ := checked
    (core.slice.iter.IteratorSliceIter.next_back.spec it lt)
  have hx : x = some w := by simpa [source] using last
  subst x
  refine ⟨left, run, ?_, i.trans zero⟩
  simpa [source] using rest

private def put (n : ℕ) (z : Pair) (v : Option (U64 × U64)) : Pair :=
  { z with snd := update n z.snd (v.map Prod.snd) }

theorem step (it : Source) (a : Slice U64) (low before after : List U64) (w old : U64)
    (source : it.slice.val = low ++ [w]) (zero : it.i = 0)
    (dest : a.val = before ++ old :: after) :
    ∃ left, DivisionZip.next ⟨it, ⟨a, after.length⟩⟩ =
        .ok (some (w, old), ⟨left, ⟨a, after.length + 1⟩⟩, put after.length) ∧
      left.slice.val = low ∧ left.i = 0 := by
  obtain ⟨left, call, value, next⟩ := read it low w source zero
  refine ⟨left, ?_, value, next⟩
  rw [DivisionZip.next]
  simp only [call, Std.bind_ok, WordDivisionTraversal.step a before after old dest]
  rfl

theorem stop (it : Source) (a : Slice U64) (empty : it.slice.val = []) :
    DivisionZip.next ⟨it, ⟨a, a.val.length⟩⟩ =
      .ok (none, ⟨it, ⟨a, a.val.length⟩⟩, fun z _ => z) := by
  have done : ¬ it.i < it.slice.val.length := by simp [empty]
  rw [DivisionZip.next, core.slice.iter.IteratorSliceIter.next_back, dite_eq_right done]
  simp only [Std.bind_ok, WordDivisionTraversal.stop]
  rfl

private theorem unfold_loop (z : Pair) (back : Pair → Pair) (d r : U64) :
    div_word_loop z back d r =
      Std.bind (div_word_loop.body d z back r) (fun t =>
        match t with
        | .done value => .ok value
        | .cont (next, f, rem) => div_word_loop next f d rem) := by
  conv => lhs; unfold div_word_loop; rw [loop.eq_1]
  congr 1
  funext t
  rcases t with (⟨a,b,c⟩|v) <;> rfl

theorem walk (d : U64) (a : Slice U64) (it : Source)
    (low high before after written : List U64) (back : Pair → Pair) (r : U64)
    (source : it.slice.val = low) (zero : it.i = 0)
    (dest : a.val = before ++ after) (size : low.length = before.length)
    (used : divideWords high d = .ok (r, written)) (small : r.val < d.val)
    (restore : ∀ (z : Pair) (tail : List U64), z.snd.slice.val = tail ++ after →
      (back z).snd.slice.val = tail ++ written) :
    ∃ t, div_word_loop ⟨it, ⟨a, after.length⟩⟩ back d r = .ok t ∧
      divideWords (low ++ high) d = .ok (t.1, t.2.snd.slice.val) := by
  induction low using List.reverseRecOn generalizing it high before after written back r with
  | nil =>
    have eq : before = [] := List.length_eq_zero_iff.mp size.symm
    subst before
    simp only [List.nil_append] at dest
    subst after
    let z : Pair := ⟨it, ⟨a, a.val.length⟩⟩
    refine ⟨(r, back z), ?_, ?_⟩
    · rw [unfold_loop]
      simp only [div_word_loop.body, stop it a source, Std.bind_ok, Std.uncurry_apply_pair, z]
    · simpa only [restore z [] rfl, List.nil_append] using used
  | append_singleton low w ih =>
    cases before using List.reverseRecOn with
    | nil => simp at size
    | append_singleton before old =>
      simp only [List.length_append, List.length_singleton, Nat.add_left_inj] at size
      simp only [List.append_assoc, List.singleton_append] at dest
      obtain ⟨left, next, leftVal, leftZero⟩ := step it a low before after w old source zero dest
      obtain ⟨q, r', call, small', _⟩ := limb_correct w r d small
      have used' : divideWords (w :: high) d = .ok (r', q :: written) := by
        simp only [divideWords, used, Std.bind_ok, call, Std.uncurry_apply_pair]
      let back' := fun z => back (put after.length z (some (w,q)))
      have restore' (z : Pair) (tail : List U64) (eq : z.snd.slice.val = tail ++ old :: after) :
          (back' z).snd.slice.val = tail ++ q :: written := by
        have keep : (put after.length z (some (w,q))).snd.slice.val = (tail ++ [q]) ++ after := by
          change (update after.length z.snd (some q)).slice.val = _
          rw [WordDivisionTraversal.write z.snd tail after old q eq, List.append_assoc, List.singleton_append]
        simpa only [List.append_assoc, List.singleton_append] using restore _ _ keep
      obtain ⟨t, go, done⟩ := ih left (w :: high) before (old :: after) (q :: written) back' r'
        leftVal leftZero dest size used' small' restore'
      refine ⟨t, ?_, ?_⟩
      · rw [unfold_loop]
        simp only [div_word_loop.body, next, call, Std.bind_ok, Std.uncurry_apply_pair]
        exact go
      · simpa only [List.append_assoc, List.singleton_append] using done

theorem result (a out : Slice U64) (d : U64)
    (pos : 0 < d.val) (fit : a.val.length ≤ out.val.length) :
    ∃ r q written, div_word a d out = .ok (r, written) ∧ divideWords a.val d = .ok (r, q) ∧
      q.length = a.val.length ∧ written.val = q ++ out.val.drop a.val.length ∧
      wordsValue a.val = wordsValue q * d.val + r.val ∧ r.val < d.val := by
  have le : a.len ≤ out.length := by
    rw [Slice.len_val]
    exact fit
  obtain ⟨⟨s, putBack⟩, call, _, len, store⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := a.len } out le)
  have size : a.val.length = s.val.length := by
    change s.val.length = a.len.val at len
    rw [Slice.len_val] at len
    exact len.symm
  obtain ⟨⟨r,z⟩, go, value⟩ := walk d s ⟨a, 0⟩ a.val [] s.val [] [] (fun v => v) 0#u64
    rfl rfl (by simp) size (by rw [divideWords]) pos (fun _ _ eq => eq)
  change div_word_loop ⟨⟨a,0⟩,⟨s,0⟩⟩ (fun v => v) d 0#u64 = .ok (r,z) at go
  simp only [List.append_nil] at value
  obtain ⟨t, q, model, width, eq, rem⟩ := divideWords_correct a.val d pos
  rw [value, Result.ok.injEq] at model
  cases model
  refine ⟨r, z.snd.slice.val, putBack z.snd.slice, ?_, value, width, ?_, eq, rem⟩
  · simp only [div_word, core.slice.Slice.iter, Slice.index_mut_SliceIndexRangeToUsizeSliceInst,
      call, core.slice.Slice.iter_mut, DivisionZip.init, Std.uncurry_apply_pair, Std.bind_ok, go]
  · rw [store]
    unfold List.setSlice!
    simp only [List.take_zero, List.nil_append, Nat.sub_zero, Nat.zero_add, width, min_eq_left fit]
    rw [← width, List.take_length]

theorem euclidean (a out : Slice U64) (d : U64)
    (pos : 0 < d.val) (fit : a.val.length ≤ out.val.length) :
    ∃ r written, div_word a d out = .ok (r, written) ∧
      written.val.length = out.val.length ∧
      wordsValue a.val = wordsValue (written.val.take a.val.length) * d.val + r.val ∧
      r.val < d.val ∧ written.val.drop a.val.length = out.val.drop a.val.length := by
  obtain ⟨r, q, written, run, _, len, val, eq, bound⟩ := result a out d pos fit
  refine ⟨r, written, run, ?_, ?_, bound, ?_⟩
  · rw [val, List.length_append, List.length_drop, len]
    omega
  · rw [val, ← len, List.take_left]
    exact eq
  · rw [val, ← len, List.drop_left]

private theorem value_append_zero (xs : List U64) (n : Nat) :
    wordsValue (xs ++ List.replicate n 0#u64) = wordsValue xs := by
  induction xs with
  | nil =>
    simp only [List.nil_append]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ]
      change 0 + radix * wordsValue (List.replicate n 0#u64) = 0
      rw [ih]
      rfl
  | cons x xs ih =>
    change x.val + radix * wordsValue (xs ++ List.replicate n 0#u64) =
      x.val + radix * wordsValue xs
    rw [ih]

theorem dividePrefix {W : Usize} (n : Array U64 W) (k : Usize) (d : U64)
    (width : k.val ≤ n.val.length)
    (unchanged : wordsValue (n.val.take k.val) = wordsValue n.val)
    (pos : 0 < d.val) :
    ∃ (q : Array U64 W) (r : Array U64 4#usize), (do
      let src ← core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U64)) n ⟨k⟩
      let (dst, back) ← lift (Array.to_slice_mut (Array.repeat W 0#u64))
      let (rem, out) ← SeparateDivision.div_word src d dst
      let r ← Array.update (Array.repeat 4#usize 0#u64) 0#usize rem
      ok (back out, r)) = .ok (q, r) ∧
      wordsValue n.val = wordsValue q.val * d.val + wordsValue r.val ∧
      wordsValue r.val < d.val := by
  have sliceVal {m : Usize} (a : Array U64 m) : a.to_slice.val = a.val := by
    simp [Array.to_slice]
  have inRange : k.val ≤ n.to_slice.length := by
    change k.val ≤ n.to_slice.val.length
    rw [sliceVal]
    exact width
  obtain ⟨src, srcRun, srcVal, _⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨k⟩ n.to_slice inRange)
  have take : src.val = n.val.take k.val := by
    simpa [List.slice, sliceVal] using srcVal
  have index : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U64)) n ⟨k⟩ = .ok src := by
    unfold core.array.Array.index
    exact srcRun
  let dest := Array.repeat W 0#u64
  have fit : src.val.length ≤ dest.to_slice.val.length := by
    rw [take]
    simp only [List.length_take, sliceVal, dest, Array.repeat_val,
      List.length_replicate]
    rw [← n.property]
    exact Nat.min_le_right _ _
  obtain ⟨r, qs, out, divRun, _, qLen, written, eq, small⟩ :=
    result src dest.to_slice d pos fit
  have size : out.val.length = W.val := by
    rw [written, List.length_append, List.length_drop, qLen, sliceVal,
      dest.property]
    rw [sliceVal, dest.property] at fit
    omega
  have qVal : wordsValue (Array.from_slice dest out).val = wordsValue qs := by
    rw [Array.from_slice_val _ _ size, written, sliceVal, Array.repeat_val,
      List.drop_replicate, value_append_zero]
  have eq' : wordsValue n.val = wordsValue qs * d.val + r.val := by
    simpa only [take, unchanged] using eq
  let remainder := Array.repeat 4#usize 0#u64
  obtain ⟨rs, remRun, remVal⟩ := checked (Array.update_spec remainder 0#usize r (by decide))
  have rem : wordsValue rs.val = r.val := by
    rw [remVal]
    simp [remainder, Array.repeat_val, wordsValue]
  refine ⟨Array.from_slice dest out, rs, ?_, ?_, ?_⟩
  · simp only [index, Array.to_slice_mut, Std.lift, Std.bind_tc_eq, Std.bind_ok,
      divRun, remRun, dest, remainder]
  · rwa [qVal, rem]
  · rwa [rem]

end Feelite.SeparateTraversal

#print axioms Feelite.SeparateTraversal.read
#print axioms Feelite.SeparateTraversal.step
#print axioms Feelite.SeparateTraversal.stop
#print axioms Feelite.SeparateTraversal.walk
#print axioms Feelite.SeparateTraversal.result
#print axioms Feelite.SeparateTraversal.euclidean
