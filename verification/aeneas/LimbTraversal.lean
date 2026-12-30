import AddTo

namespace Feelite.LimbTraversal

open Aeneas Aeneas.Std
open AddToWords (Carry Borrow)
open AddTo (pad)
open DivisionProof (checked)
open feelite_decnum.radix_carry (LimbOp combine_word)
open ControlFlow

abbrev Destination := core.slice.iter.IterMut U64
abbrev Item := U64 × U64 × U64

theorem wordAt (s : Slice U64) (i : Usize) (n : Nat) (y : U64)
    (atIndex : (pad s.val n)[i.val]? = some y) :
    s.val[i.val]?.getD 0#u64 = y := by
  unfold pad at atIndex
  by_cases h : i.val < s.val.length
  · rw [List.getElem?_append_left h] at atIndex
    rw [atIndex]
    rfl
  · have le := Nat.le_of_not_gt h
    rw [List.getElem?_append_right le, List.getElem?_replicate] at atIndex
    rw [List.getElem?_eq_none le]
    split at atIndex <;> simp_all

structure Adapter (I : Type) where
  next : I → Result (Option Item × I × (I → Option Item → I))
  target : I → Destination
  replace : I → Destination → I
  replaced : ∀ m out, target (replace m out) = out
  intoIter : I → Result (I × (I → I))

variable {I : Type}

def Adapter.restore (it : Adapter I) (m later : I) : I := it.replace m (it.target later)

noncomputable def body (it : Adapter I) (op : LimbOp) (back : I → Destination) (carry : Bool) (m : I) :
    Result (ControlFlow ((I → Destination) × Bool × I) (Bool × Destination)) := do
  let (item, next, put) ← it.next m
  match item with
  | none => .ok (done (carry, back (it.restore m (put next none))))
  | some t =>
    let (x, y, _) := t
    let (z, c) ← combine_word x y carry op
    .ok (cont (fun later => back (it.restore m (put later (some (x, y, z)))), c, next))

noncomputable def run (it : Adapter I) (back : I → Destination) (op : LimbOp) (carry : Bool) (m : I) :=
  loop (fun (k, c, state) => body it op k c state) (back, carry, m)

noncomputable def combine (it : Adapter I) (words : I) (op : LimbOp) := do
  let (m, undo) ← it.intoIter words
  let (carry, out) ← run it it.target op false m
  .ok (carry, it.restore words (undo (it.replace m out)))

private theorem unfoldLoop (it : Adapter I) (back : I → Destination) (op : LimbOp)
    (c : Bool) (m : I) :
    run it back op c m =
      Std.bind (body it op back c m) (fun r =>
        match r with
        | .done result => .ok result
        | .cont (f, carry, next) => run it f op carry next) := by
  conv => lhs; unfold run; rw [loop.eq_1]
  congr 1
  funext r
  rcases r with (⟨f,b,m⟩|v) <;> rfl

abbrev Read := Usize → U64 → U64 → Prop

def Reads (a b : List U64) (read : Read) : Prop :=
  ∀ (i : Usize) (x y : U64), a[i.val]? = some x → b[i.val]? = some y → read i x y

structure Slots (it : Adapter I) (read : Read) (dest : Slice U64) (cursor : Usize → I)
    (position : Nat → Prop) : Prop where
  stop : ∀ i : Usize, i.val = dest.val.length →
    ∃ next put, it.next (cursor i) = .ok (none, next, put) ∧
      (it.target (put next none)).slice = dest ∧ position (it.target (put next none)).i
  step : ∀ (i j : Usize) (x y : U64), i.val < dest.val.length → read i x y →
    i + 1#usize = Result.ok j → j.val = i.val + 1 →
    ∃ old put, it.next (cursor i) = .ok (some (x, y, old), cursor j, put) ∧
      ∀ (later : Destination) (z : U64), later.slice.val.length = dest.val.length →
        position later.i →
        let out := it.target (put (it.replace (cursor j) later) (some (x, y, z)))
        out.slice = later.slice.setAtNat i.val z ∧ position out.i

private theorem sweep (it : Adapter I) (ha : Carry) (hb : Borrow)
    (a b : List U64) (dest : Slice U64) (width : dest.val.length = a.length)
    {read : Read} (reads : Reads a b read)
    {cursor : Usize → I} {position : Nat → Prop} (visits : Slots it read dest cursor position)
    (sub : Bool) (xs ys : List U64) (c : Bool) (i : Usize) (back : I → Destination)
    (pos : i.val ≤ a.length) (left : a.drop i.val = xs)
    (right : b.drop i.val = ys)
    (same : xs.length = ys.length) :
    ∃ zs carry, ∃ final : Destination, AddToWords.run sub c xs ys = .ok (zs, carry) ∧
      run it back (LimbOp.ofSub sub) c (cursor i) = .ok (carry, back (it.replace (cursor i) final)) ∧
      position final.i ∧ final.slice.val.length = dest.val.length ∧
      final.slice.val = dest.val.take i.val ++ zs := by
  induction xs generalizing ys c i back with
  | nil =>
    have stopAt : i.val = a.length := by
      have h := congrArg List.length left
      simp only [List.length_drop, List.length_nil] at h
      omega
    have empty : ys = [] := by simpa using same.symm
    subst ys
    obtain ⟨next, put, stop, restored, endPos⟩ := visits.stop i (stopAt.trans width.symm)
    refine ⟨[], c, it.target (put next none), rfl, ?_, endPos, ?_, ?_⟩
    · rw [unfoldLoop, body]
      simp only [stop, Std.bind_ok, Std.uncurry_apply_pair, Adapter.restore]
    · rw [restored]
    · rw [restored, stopAt, ← width, List.take_length, List.append_nil]
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      have getX : a[i.val]? = some x := by
        have h := List.getElem?_drop (xs := a) (i := i.val) (j := 0)
        rw [left, Nat.add_zero] at h
        exact h.symm
      have getY : b[i.val]? = some y := by
        have h := List.getElem?_drop (xs := b) (i := i.val) (j := 0)
        rw [right, Nat.add_zero] at h
        exact h.symm
      have lt := (List.getElem?_eq_some_iff.mp getX).1
      have fit : i.val + (1#usize).val ≤ Usize.max := Nat.le_trans (lt.trans_eq width.symm) dest.property
      obtain ⟨j, inc, incVal⟩ := checked (Usize.add_spec (x := i) (y := 1#usize) fit)
      change j.val = i.val + 1 at incVal
      obtain ⟨z, d, word, _⟩ := RadixCombineChecked.extractedWord_arithmetic ha hb x y c sub
      obtain ⟨old, put, next, writes⟩ := visits.step i j x y (lt.trans_eq width.symm)
        (reads i x y getX getY) inc incVal
      let saved := fun later => it.restore (cursor i) (put later (some (x, y, z)))
      obtain ⟨zs, carry, final, run, loopRun, endPos, size, values⟩ :=
        ih ys d j (fun later => back (saved later)) (by omega)
          (by rw [incVal, ← List.drop_drop, left]; rfl)
          (by rw [incVal, ← List.drop_drop, right]; rfl) (Nat.succ.inj same)
      have room : i.val < dest.val.length := width.symm ▸ lt
      obtain ⟨restored, closed⟩ := writes final z size endPos
      refine ⟨z :: zs, carry, _, ?_, ?_, closed, ?_, ?_⟩
      · simp only [AddToWords.run, word, run, Std.bind_ok, Std.uncurry_apply_pair]
      · rw [unfoldLoop, body]
        simp only [next, word, Std.bind_ok, Std.uncurry_apply_pair]
        exact loopRun
      · rw [restored]
        simpa [Slice.setAtNat] using size
      · rw [restored]
        simp [Slice.setAtNat]
        rw [values, incVal, List.take_succ_eq_append_getElem room, List.append_assoc]
        have len := List.length_take_of_le room.le
        rw [List.set_append_right _ _ len.le, len, Nat.sub_self]
        rfl

theorem traversal (it : Adapter I) (ha : Carry) (hb : Borrow)
    {a b : List U64} {dest : Slice U64} (sub : Bool)
    (width : a.length = dest.val.length) (same : a.length = b.length)
    {read : Read} (reads : Reads a b read)
    {cursor : Usize → I} {position : Nat → Prop} (visits : Slots it read dest cursor position) :
    ∃ carry, ∃ out : Destination, position out.i ∧ out.slice.val.length = dest.val.length ∧
      AddToWords.run sub false a b = .ok (out.slice.val, carry) ∧
      run it it.target (LimbOp.ofSub sub) false (cursor 0#usize) = .ok (carry, out) := by
  obtain ⟨zs, carry, final, values, call, endPos, size, data⟩ := sweep it ha hb a b dest width.symm
    reads visits sub a b false 0#usize it.target (Nat.zero_le _) (by simp) (by simp) same
  rw [it.replaced] at call
  exact ⟨carry, final, endPos, size, by simpa [data] using values, call⟩

def Access (it : Adapter I) (read : Read) (dest : Slice U64)
    (words : I) (write : I → Slice U64) : Prop :=
  ∃ cursor undo, it.intoIter words = .ok (cursor 0#usize, undo) ∧
    Slots it read dest cursor (fun _ => True) ∧
    ∀ out : Destination, out.slice.val.length = dest.val.length →
      write (it.restore words (undo (it.replace (cursor 0#usize) out))) = out.slice

theorem combined (it : Adapter I) (ha : Carry) (hb : Borrow)
    {a b : List U64} {dest : Slice U64} (sub : Bool)
    (width : a.length = dest.val.length) (same : a.length = b.length)
    {read : Read} (reads : Reads a b read) {words : I} {write : I → Slice U64}
    (access : Access it read dest words write) :
    ∃ carry last, AddToWords.run sub false a b = .ok ((write last).val, carry) ∧
      combine it words (LimbOp.ofSub sub) = .ok (carry, last) := by
  obtain ⟨cursor, undo, init, visits, written⟩ := access
  obtain ⟨carry, out, _, size, run, call⟩ := traversal it ha hb sub width same reads visits
  exact ⟨carry, it.restore words (undo (it.replace (cursor 0#usize) out)),
    by rw [written out size]; exact run,
    by simp only [combine, init, bind_tc_ok, call]⟩

end Feelite.LimbTraversal

#print axioms Feelite.LimbTraversal.traversal
#print axioms Feelite.LimbTraversal.combined
