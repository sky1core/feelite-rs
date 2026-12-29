import LimbTraversal
import VarianceWords
import DivisionWordSearch
import Batteries.Tactic.OpenPrivate

namespace Feelite.OrderedTraversal

open Aeneas Aeneas.Std
open OrderedWords
open DivisionZip (Pair Source Destination)
open AddToWords (Carry Borrow)
open AddTo (pad)
open DivisionProof (checked)
open feelite_decnum.radix_carry (LimbOp)
open RootCall.feelite_decnum.wide.mean.limb_workspace
open RootCall.feelite_decnum.wide.mean.limb_workspace.combine_ordered (visit)
open LimbTraversal (wordAt)

def state (a b dest : Slice U64) (i : Usize) : Mapped :=
  ⟨⟨⟨⟨a, i.val⟩, ⟨dest, i.val⟩⟩, i⟩, b⟩

structure Contract (lib : Calls) : Prop where
  copied : ∀ o, lib.copied core.marker.CopyU64 o = .ok o
  zip : ∀ a dest, lib.zip ⟨a, 0⟩ dest = OrderedWords.zip ⟨a, 0⟩ dest
  enumerate : ∀ a dest, lib.enumerate ⟨⟨a, 0⟩, ⟨dest, 0⟩⟩ =
    OrderedWords.enumerate ⟨⟨a, 0⟩, ⟨dest, 0⟩⟩
  map : ∀ a b dest, lib.map (state a b dest 0#usize).iter b =
    .ok (state a b dest 0#usize, fun later => later.iter)
  intoIter : ∀ a b dest, lib.intoIter (state a b dest 0#usize) =
    .ok (state a b dest 0#usize, id)
  step : ∀ (a b dest : Slice U64) (i : Usize), dest.val.length = a.val.length →
    i.val ≤ a.val.length → lib.next (visit lib) (state a b dest i) =
      OrderedWords.next (visit lib) (state a b dest i)

theorem realizable : Contract model :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl⟩

variable {lib : Calls}

private theorem readWord (copied : ∀ o, lib.copied core.marker.CopyU64 o = .ok o)
    (s : Slice U64) (i : Usize) (x y old : U64)
    (get : s.val[i.val]?.getD 0#u64 = y) :
    visit lib s (i, x, old) = .ok ((x, y, old), s, id) := by
  have lookup : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U64) s i =
      .ok s.val[i.val]? := by
    change Result.ok s[i]? = _
    simp [getElem?_def]
  simp [visit, lookup, Std.bind_ok, copied, lift, core.option.Option.unwrap_or]
  cases v : s.val[i.val]? <;> simp [v] at get <;> subst y <;> exact ⟨rfl, rfl⟩

noncomputable def adapter (lib : Calls) : LimbTraversal.Adapter Mapped where
  next := lib.next (visit lib)
  target m := m.iter.iter.snd
  replace m out := { m with iter := { m.iter with iter :=
    { m.iter.iter with snd := out } } }
  replaced _ _ := rfl
  intoIter := lib.intoIter

theorem loop_eq (lib : Calls) : combine_loop lib = LimbTraversal.run (adapter lib) := rfl

theorem combine_eq (lib : Calls) : combine lib = LimbTraversal.combine (adapter lib) := rfl

def read (lib : Calls) (a b : Slice U64) : LimbTraversal.Read :=
  fun i x y => a.val[i.val]? = some x ∧
    ∀ old, visit lib b (i, x, old) = .ok ((x, y, old), b, id)

private theorem reads (copied : ∀ o, lib.copied core.marker.CopyU64 o = .ok o) (a b : Slice U64) :
    LimbTraversal.Reads a.val (pad b.val a.val.length) (read lib a b) :=
  fun i x y left right => ⟨left, fun old => readWord copied b i x y old (wordAt b i _ y right)⟩

theorem slots (std : Contract lib) (a b dest : Slice U64)
    (width : dest.val.length = a.val.length) (position : Nat → Prop)
    (endPos : position a.val.length) :
    LimbTraversal.Slots (adapter lib) (read lib a b) dest (state a b dest) position := by
  refine ⟨?_, ?_⟩
  · intro i atEnd
    rw [width] at atEnd
    simp only [adapter]
    have h : ¬ i.val < a.len.val := by rw [Slice.len_val]; exact Nat.not_lt.mpr atEnd.ge
    have halt : core.slice.iter.IteratorSliceIter.next (T := U64) ⟨a, i.val⟩ =
        .ok (none, ⟨a, i.val⟩) := dite_eq_right h
    rw [std.step a b dest i width atEnd.le]
    simp only [state, OrderedWords.next, halt, Std.bind_ok, Std.uncurry_apply_pair]
    exact ⟨_, _, rfl, rfl, by simpa [atEnd] using endPos⟩
  · rintro i j x y fits ⟨left, visitEq⟩ inc pos
    simp only [adapter]
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp left
    have valid : i.val < a.len.val := by rw [Slice.len_val]; exact lt
    have bound : i.val < dest.len.val := by rw [Slice.len_val]; exact fits
    let old : U64 := dest.val[i.val]
    have input : core.slice.iter.IteratorSliceIter.next (T := U64) ⟨a, i.val⟩ =
        .ok (some x, ⟨a, j.val⟩) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dite_eq_left (show (⟨a, i.val⟩ : Source).i < a.len.val from valid), pos, ← eq]
      rfl
    have cell : core.slice.iter.IteratorIterMut.next (T := U64) ⟨dest, i.val⟩ =
        .ok (some old, ⟨dest, j.val⟩, fun it o =>
          match o with
          | none => it
          | some w => { it with slice := it.slice.setAtNat i.val w }) := by
      unfold core.slice.iter.IteratorIterMut.next
      rw [dite_eq_left (show (⟨dest, i.val⟩ : Destination).i < dest.len.val from bound), pos]
      dsimp only
      congr 3
      funext it o
      cases o <;> rfl
    rw [std.step a b dest i width lt.le]
    simp only [state, OrderedWords.next, input, cell, inc, visitEq,
      Std.bind_ok, Std.uncurry_apply_pair]
    exact ⟨old, _, rfl, fun _ _ _ p => ⟨rfl, p⟩⟩

theorem traversal (std : Contract lib) (ha : Carry) (hb : Borrow)
    (a b dest : Slice U64) (sub : Bool)
    (fits : b.val.length ≤ a.val.length) (width : dest.val.length = a.val.length) :
    ∃ carry, ∃ out : Slice U64,
      AddToWords.run sub false a.val (pad b.val a.val.length) = .ok (out.val, carry) ∧
      combine lib (state a b dest 0#usize) (LimbOp.ofSub sub) =
        .ok (carry, ⟨⟨⟨⟨a, 0⟩, ⟨out, a.val.length⟩⟩, 0#usize⟩, b⟩) := by
  have same : a.val.length = (pad b.val a.val.length).length := by
    simp only [pad, List.length_append, List.length_replicate]; omega
  obtain ⟨carry, out, endPos, _, run, call⟩ :=
    LimbTraversal.traversal (adapter lib) ha hb sub width.symm same (reads std.copied a b)
      (slots std a b dest width (· = a.val.length) rfl)
  rw [← loop_eq] at call
  refine ⟨carry, out.slice, run, ?_⟩
  simp only [combine, std.intoIter, Std.bind_ok, Std.uncurry_apply_pair]
  change (Std.bind (combine_loop lib (adapter lib).target (LimbOp.ofSub sub) false
    (state a b dest 0#usize)) _) = _
  rw [call, Std.bind_ok]
  change out.i = a.val.length at endPos
  rw [← endPos]
  rfl

def write (z : Pair) (unzip : Pair → Slice U64) (e : Indexed) (undo : Indexed → Pair)
    (words : Mapped) (back : Mapped → Indexed) (m : Mapped) : Slice U64 :=
  let last := back { words with iter := { words.iter with iter :=
    { words.iter.iter with snd := m.iter.iter.snd } } }
  let pair := undo { e with iter := { e.iter with snd := last.iter.snd } }
  unzip { z with snd := pair.snd }

def Access (lib : Calls) : Prop :=
  ∀ a b dest : Slice U64, b.val.length ≤ a.val.length → dest.val.length = a.val.length →
    ∃ z unzip e undo words back, lib.zip ⟨a, 0⟩ dest = .ok (z, unzip) ∧
      lib.enumerate z = .ok (e, undo) ∧ lib.map e b = .ok (words, back) ∧
      LimbTraversal.Access (adapter lib) (read lib a b) dest words (write z unzip e undo words back)

theorem access (std : Contract lib) : Access lib := by
  intro a b init _ width
  have zipCall : lib.zip ⟨a, 0⟩ init =
      .ok (⟨⟨a, 0⟩, ⟨init, 0⟩⟩, fun later => later.snd.slice) := by
    simp only [std.zip, OrderedWords.zip, core.slice.Slice.iter_mut, DivisionZip.init,
      Std.bind_ok, Std.uncurry_apply_pair]
    rfl
  have enumCall : lib.enumerate ⟨⟨a, 0⟩, ⟨init, 0⟩⟩ =
      .ok ((state a b init 0#usize).iter, fun later => later.iter) := by
    simp only [std.enumerate, OrderedWords.enumerate,
      core.iter.traits.iterator.Iterator.enumerate.default, Std.bind_ok]
    rfl
  exact ⟨_, _, _, _, _, _, zipCall, enumCall, std.map a b init, state a b init, id,
    std.intoIter a b init, slots std a b init width _ trivial, fun _ _ => rfl⟩

open DivisionCorePremises (wordsValue wordsValue_lt radix)
open RadixCombineChecked (bit)
open private padded from AddTo
open private clean_of_full from SumDecimalAlignmentInto
open private extractedRPosition extractedMapOr from DivisionCorePremises
open SumDecimalAlignmentSpec (Clean)
open VarianceWords (Combine Written clean_trimmed readPrefix)

def Search : Prop := SliceSearch.LastIndex DivisionWordSearch.find

private theorem used (search : Search) (s : Slice U64) :
    ∃ u, feelite_decnum.payload.integer_words s = .ok u ∧ DivisionProof.Trimmed s.val u.val := by
  unfold feelite_decnum.payload.integer_words
  simp only [core.slice.Slice.iter, Std.bind_ok]
  change ∃ u, Std.bind (extractedRPosition ⟨s, 0⟩)
    (fun (o, _) => extractedMapOr o) = .ok u ∧ _
  rw [DivisionProof.search_bind (DivisionWordSearch.premise search _ rfl) _ fun _ _ _ => rfl]
  exact DivisionProof.search_used_by extractedMapOr (bound := Usize.max)
    ⟨rfl, fun _ _ => rfl⟩
    s.val s rfl s.property

private noncomputable def finish (width : Usize) (out : Slice U64) (carry : Bool) :
    Result (Usize × Slice U64) := do
  if carry then
    let updated ← Slice.update out width 1#u64
    let n ← width + 1#usize
    .ok (n, updated)
  else
    let part ← core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeToUsizeSlice U64) out { «end» := width }
    let n ← feelite_decnum.payload.integer_words part
    .ok (n, out)

private theorem writeback (a b dest init : Slice U64)
    (back : Slice U64 → Slice U64) (sub carry : Bool) (safe : sub → carry = false)
    (index : core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
      ⟨a.len⟩ dest = .ok (init, back))
    {z unzip e undo words unmap last} (zipCall : lib.zip ⟨a, 0⟩ init = .ok (z, unzip))
    (enumCall : lib.enumerate z = .ok (e, undo)) (mapCall : lib.map e b = .ok (words, unmap))
    (loopRun : combine lib words (LimbOp.ofSub sub) = .ok (carry, last)) :
    combine_ordered.withIter lib a b (LimbOp.ofSub sub) dest =
      finish a.len (back (write z unzip e undo words unmap last)) carry := by
  simp only [combine_ordered.withIter, core.slice.Slice.iter, Std.bind_ok,
    Slice.index_mut_SliceIndexRangeToUsizeSliceInst, index,
    Std.uncurry_apply_pair, zipCall, enumCall, mapCall, loopRun]
  cases sub <;> cases carry <;>
    simp [LimbOp.ofSub, finish, write, Std.bind_ok, massert] at safe ⊢

private theorem written (search : Search) (width : Usize) (zs out : Slice U64)
    (carry : Bool) (size : zs.val.length = width.val)
    (front : out.val.take width.val = zs.val)
    (room : width.val ≤ out.val.length) (extra : carry → width.val < out.val.length) :
    Written (finish width out carry) out.val.length
      (wordsValue zs.val + radix ^ width.val * bit carry) := by
  cases carry with
  | false =>
    obtain ⟨s, call, part⟩ := readPrefix out width room
    obtain ⟨u, trim, clean⟩ := used search s
    have data : s.val = zs.val := part.trans front
    rw [data] at clean
    have le := clean.1.trans size.le
    have kept : out.val.take u.val = zs.val.take u.val := by
      rw [← front, List.take_take, Nat.min_eq_left le]
    refine ⟨u, out, ?_, rfl, ?_⟩
    · simp only [finish, Bool.false_eq_true, ite_false, call, trim, Std.bind_ok]
    · unfold Clean
      rw [kept, show bit false = 0 from rfl, Nat.mul_zero, Nat.add_zero]
      exact ⟨le.trans room, (clean_trimmed clean).2⟩
  | true =>
    have lt := extra rfl
    obtain ⟨out1, update, data⟩ := checked (Slice.update_spec out width 1#u64 lt)
    have changed : out1.val = out.val.set width.val 1#u64 := by
      rw [data, Slice.set_val_eq]
    have fit : width.val + (1#usize).val ≤ Usize.max := Nat.le_trans lt out.property
    obtain ⟨u, inc, plus⟩ := checked (Usize.add_spec (x := width) (y := 1#usize) fit)
    change u.val = width.val + 1 at plus
    have len : out1.val.length = out.val.length := by rw [changed, List.length_set]
    have inside : width.val < out1.val.length := lt.trans_eq len.symm
    have head : out1.val.take u.val = zs.val ++ [1#u64] := by
      rw [plus, List.take_succ_eq_append_getElem inside]
      simp only [changed, List.getElem_set_self, List.take_set_of_le le_rfl, front]
    have value : wordsValue (out1.val.take u.val) =
        wordsValue zs.val + radix ^ width.val * bit true := by
      rw [head, DivisionProof.words_append, size, DivisionProof.words_cons, DivisionProof.words_nil,
        Nat.mul_zero, Nat.add_zero]
      rfl
    refine ⟨u, out1, ?_, len, clean_of_full ?_ value⟩
    · simp only [finish, ite_true, update, inc, Std.bind_ok]
    · refine ⟨by omega, by omega, ?_⟩
      rw [value, plus, Nat.add_sub_cancel, show bit true = 1 from rfl, Nat.mul_one]
      omega

theorem fromSlots (copied : ∀ o, lib.copied core.marker.CopyU64 o = .ok o)
    (each : Access lib) (search : Search) (ha : Carry) (hb : Borrow) :
    Combine (combine_ordered.withIter lib) := by
  intro a b sub dest fits order capacity
  have room : a.len.val ≤ dest.val.length := by change a.val.length ≤ _; omega
  obtain ⟨⟨init, back⟩, index, _, hlen, hback⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨a.len⟩ dest room)
  obtain ⟨z, unzip, e, undo, words, unmap, zipCall, enumCall, mapCall, visits⟩ := each a b init fits hlen
  have same : a.val.length = (pad b.val a.val.length).length := by
    simp only [pad, List.length_append, List.length_replicate]; omega
  obtain ⟨next, last, run, call⟩ :=
    LimbTraversal.combined (adapter lib) ha hb sub hlen.symm same (reads copied a b) visits
  rw [← combine_eq] at call
  let zs := write z unzip e undo words unmap last
  change AddToWords.run sub false a.val (pad b.val a.val.length) = .ok (zs.val, next) at run
  obtain ⟨xs, carry, run', width, value⟩ :=
    AddToWords.correct ha hb sub false a.val (pad b.val a.val.length) same
  rw [run] at run'
  obtain ⟨values, flag⟩ := Prod.mk.inj (Result.ok_injective run')
  subst xs carry
  rw [padded] at value
  have safe : sub → next = false := by
    rintro rfl
    have bound := wordsValue_lt zs.val
    rw [width] at bound
    have le := order rfl
    cases next
    · rfl
    · simp only [ite_true, bit, Bool.false_eq_true, ite_false, Nat.mul_one] at value
      omega
  have restored : (back zs).val = zs.val ++ dest.val.drop a.len.val := by
    rw [hback, List.setSlice!, List.take_zero, List.nil_append, Nat.sub_zero, Nat.zero_add,
      Nat.min_eq_left (width.trans_le room), List.take_length, width]
    rfl
  have len : (back zs).val.length = dest.val.length := by
    rw [restored, List.length_append, List.length_drop, width]
    exact Nat.add_sub_of_le room
  have head : (back zs).val.take a.len.val = zs.val := by
    rw [restored, ← show zs.val.length = a.len.val from width,
      List.take_append_of_le_length le_rfl, List.take_length]
  have extra : next → a.len.val < (back zs).val.length := by
    intro h
    have add : sub = false := by
      cases sub with
      | false => rfl
      | true => rw [safe rfl] at h; contradiction
    rw [len]
    change a.val.length < dest.val.length
    simpa [add] using capacity
  have h := written search a.len zs (back zs) next width head (len.symm ▸ room) extra
  rw [writeback a b dest init back sub next safe index zipCall enumCall mapCall call, ← len]
  convert h using 1
  change _ = wordsValue zs.val + radix ^ a.val.length * bit next
  cases sub with
  | false => symm; simpa [bit] using value
  | true =>
    have no := safe rfl
    simp [no, bit] at value ⊢
    omega

theorem result (std : Contract lib) (search : Search) (ha : Carry) (hb : Borrow) :
    Combine (combine_ordered.withIter lib) :=
  fromSlots std.copied (access std) search ha hb

theorem supplies (search : Search) (ha : Carry) (hb : Borrow) : Combine combine_ordered :=
  result realizable search ha hb

end Feelite.OrderedTraversal

#print axioms Feelite.OrderedTraversal.realizable
#print axioms Feelite.OrderedTraversal.loop_eq
#print axioms Feelite.OrderedTraversal.combine_eq
#print axioms Feelite.OrderedTraversal.slots
#print axioms Feelite.OrderedTraversal.access
#print axioms Feelite.OrderedTraversal.fromSlots
#print axioms Feelite.OrderedTraversal.traversal
#print axioms Feelite.OrderedTraversal.result
#print axioms Feelite.OrderedTraversal.supplies
