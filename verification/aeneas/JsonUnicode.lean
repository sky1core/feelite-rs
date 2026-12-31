import JsonEscape

namespace Feelite.JsonUnicode

open JsonEscape

open Aeneas Aeneas.Std JsonExtract
open JsonExtract.json_wire (Writer)
open JsonExtract.core.str.iter (CharIndices)
open JsonExtract.core.str.iter.CharIndices.Insts.CoreIterTraitsIteratorIteratorPairUsizeChar (next)
open JsonWire (Buffer Writes put atom unit followedBy concatenate)

noncomputable section

def utf8 (c : Char) := (String.utf8EncodeChar c).map UInt8.toNat

def spell (c : Char) : List Nat := (escape c.toNat).getD (utf8 c)

theorem bounded (c : Char) : (spell c).length ≤ 6 * (utf8 c).length := by
  have pos : 0 < (utf8 c).length := by simpa [utf8] using c.utf8Size_pos
  unfold spell escape
  have branch {p : Prop} [Decidable p] {x y : Option (List Nat)}
      (hx : (x.getD (utf8 c)).length ≤ 6 * (utf8 c).length)
      (hy : (y.getD (utf8 c)).length ≤ 6 * (utf8 c).length) :
      ((if p then x else y).getD (utf8 c)).length ≤ 6 * (utf8 c).length := by
    split <;> assumption
  iterate 13
    apply branch
    · simp only [Option.getD_some, unicode, List.length_cons, List.length_nil]
      omega
  simp only [Option.getD_none]
  omega

theorem bound (cs : List Char) : (cs.flatMap spell).length ≤ 6 * (cs.flatMap utf8).length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have := bounded c
    simp only [List.flatMap_cons, List.length_append]
    omega

theorem no_shrink (c : Char) : (utf8 c).length ≤ (spell c).length := by
  have ascii (h : c.toNat ≤ 127) : c.utf8Size = 1 :=
    Char.utf8Size_eq_one_iff.mpr (UInt32.le_iff_toNat_le.mpr h)
  have width : (utf8 c).length = c.utf8Size := by
    simp only [utf8, List.length_map, String.length_utf8EncodeChar]
  have branch {p : Prop} [Decidable p] {x y : Option (List Nat)}
      (hx : p → (utf8 c).length ≤ (x.getD (utf8 c)).length)
      (hy : (utf8 c).length ≤ (y.getD (utf8 c)).length) :
      (utf8 c).length ≤ ((if p then x else y).getD (utf8 c)).length := by
    split
    · exact hx ‹p›
    · exact hy
  unfold spell escape
  iterate 7
    apply branch
    · intro eq
      change (utf8 c).length ≤ 2
      rw [width, ascii (by omega)]
      decide
  iterate 6
    apply branch
    · intro _
      change (utf8 c).length ≤ 6
      exact width.le.trans (c.utf8Size_le_four.trans (by decide))
  exact le_rfl

theorem quoted_no_shrink (cs : List Char) :
    (cs.flatMap utf8).length ≤ (cs.flatMap spell).length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.length_append]
    exact Nat.add_le_add (no_shrink c) ih

inductive Scan : CharIndices → Nat → List Char → Prop where
  | done {it it' pos} : next it = .ok (none, it') → Scan it pos []
  | step {it it' pos} {i : Usize} {c : Char} {tail} :
      next it = .ok (some (i, c), it') → i.val = pos → Scan it' (pos + c.utf8Size) tail →
      Scan it pos (c :: tail)

structure Library : Prop where
  indices : ∀ (s : Str) (cs : List Char), raw s = cs.flatMap utf8 →
    ∃ it, core.str.Str.char_indices s = .ok it ∧ Scan it 0 cs
  view : ∀ (s : Str) (cs : List Char), raw s = cs.flatMap utf8 → core.str.Str.as_bytes s = .ok s
  width : ∀ c, ∃ n, core.char.methods.Char.len_utf8 c = .ok n ∧ n.val = c.utf8Size

theorem cut (s : Slice U8) (start i : Usize) (p r : List Nat) (atEnd : start.val + p.length = i.val)
    (fits : i.val ≤ s.val.length) (part : (raw s).drop start.val = p ++ r) :
    ∃ b, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      s ⟨start, i⟩ = .ok b ∧ raw b = p := by
  obtain ⟨b, run, eq, _⟩ := DivisionProof.checked
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨start, i⟩ s
      (by simp only [UScalar.le_equiv]; omega) fits)
  refine ⟨b, run, ?_⟩
  unfold raw at *
  rw [eq, List.slice, List.map_take, List.map_drop, part,
    show i.val - start.val = p.length by omega, List.take_left]

theorem rest (s : Slice U8) (start : Usize) (h : start.val ≤ s.val.length) :
    ∃ b, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      s ⟨start⟩ = .ok b ∧ raw b = (raw s).drop start.val := by
  obtain ⟨t, run, eq, _⟩ := DivisionProof.checked
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨start⟩ s h)
  refine ⟨t, run, ?_⟩
  simp only [raw, eq, List.map_drop]

theorem pass (lib : Library) (buffer : Buffer) (s : Str) (view : core.str.Str.as_bytes s = .ok s)
    {it : CharIndices} {pos : Nat} {cs : List Char} (scan : Scan it pos cs)
    (start : Usize) (p : List Nat) (first : start.val ≤ s.val.length)
    (off : start.val + p.length = pos)
    (part : (raw s).drop start.val = p ++ cs.flatMap utf8) :
    Writes (p ++ cs.flatMap spell ++ [34]) (fun w => Writer.quoted_loop it w s start) := by
  induction scan generalizing start p with
  | done read =>
    obtain ⟨b, suffix, eq⟩ := rest s start first
    simp only [List.flatMap_nil, List.append_nil] at part ⊢
    rw [part] at eq
    have putRest : Writes p (·.put b) := by rw [← eq]; exact put buffer b
    apply JsonWire.congr (concatenate putRest (atom buffer 34#u8))
    intro w
    rw [Writer.quoted_loop.eq_1]
    simp only [read, Std.uncurry_apply_pair, Std.bind_ok, view]
    erw [Std.bind_ok, suffix, Std.bind_ok]
    simp only [followedBy, unit, lift, Std.bind_ok]
    rfl
  | @step it it' pos i c tail read atPos _ ih =>
    have run := JsonEscape.step s start read
    simp only [List.flatMap_cons] at part ⊢
    have here : start.val + p.length = i.val := off.trans atPos.symm
    unfold Selected at run
    cases h : escape c.toNat with
    | none =>
      simp only [h] at run
      simp only [spell, h, Option.getD_none]
      have rest := ih start (p ++ utf8 c) first (by
        rw [List.length_append, utf8, List.length_map, String.length_utf8EncodeChar]
        omega) (by simpa only [List.append_assoc] using part)
      simpa only [List.append_assoc] using JsonWire.congr rest (fun w => (run w).symm)
    | some codes =>
      simp only [h] at run
      obtain ⟨e, result, eq⟩ := run
      simp only [spell, h, Option.getD_some]
      have length := congrArg List.length part
      simp only [List.length_drop, List.length_append, raw, List.length_map] at length
      have width : (utf8 c).length = c.utf8Size := by simp [utf8, String.length_utf8EncodeChar]
      rw [width] at length
      have fits : i.val + c.utf8Size ≤ s.val.length := by omega
      obtain ⟨b, cutRun, vals⟩ := cut s start i p _ here (by omega) part
      obtain ⟨n, hn, len⟩ := lib.width c
      have max : s.val.length ≤ Usize.max := by scalar_tac
      obtain ⟨j, add, hj⟩ := DivisionProof.checked (Usize.add_spec (x := i) (y := n) (by omega))
      rw [len] at hj
      have suffix : (raw s).drop j.val = tail.flatMap utf8 := by
        have atChar : j.val = start.val + (p ++ utf8 c).length := by
          rw [List.length_append, width, hj]
          omega
        rw [atChar, ← List.drop_drop, part, ← List.append_assoc, List.drop_left]
      have next := ih j [] (by omega) (by simp [hj, atPos]) (by simpa using suffix)
      simp only [List.nil_append] at next
      have runB : Writes p (·.put b) := by rw [← vals]; exact put buffer b
      have runE : Writes codes (·.put e) := by rw [← eq]; exact put buffer e
      rw [List.append_assoc p, List.append_assoc codes]
      apply JsonWire.congr (concatenate runB (concatenate runE next))
      intro w
      rw [result w]
      unfold flush followedBy
      erw [view, Std.bind_ok, cutRun, Std.bind_ok]
      simp only [hn, add, Std.bind_ok]

def quoted (cs : List Char) := [34] ++ cs.flatMap spell ++ [34]

theorem quote (lib : Library) (buffer : Buffer) (s : Str) (cs : List Char)
    (text : raw s = cs.flatMap utf8) : Writes (quoted cs) (·.quoted s) := by
  obtain ⟨it, indices, scan⟩ := lib.indices s cs text
  have tail := pass lib buffer s (lib.view s cs text) scan 0#usize [] (by simp) rfl (by simp [text])
  unfold quoted
  rw [List.append_assoc]
  apply JsonWire.congr (concatenate (atom buffer 34#u8) tail)
  intro w
  unfold unit followedBy Writer.quoted
  simp only [lift, indices, Std.bind_ok]
  rfl

theorem encoding (s : Str) (t : String) (text : RenderText.Bytes s t) :
    raw s = t.toList.flatMap utf8 := by
  unfold RenderText.Bytes at text
  rw [String.toUTF8_eq_toByteArray, ← String.utf8Encode_toList] at text
  rw [List.utf8Encode, List.toList_data_toByteArray, List.map_flatMap] at text
  exact text

theorem stringBound {s : Str} {x} (h : RenderText.Bytes s x) :
    (quoted x.toList).length ≤ 6 * s.val.length + 2 := by
  have limit := bound x.toList
  rw [← encoding _ _ h] at limit
  simp only [raw, List.length_map] at limit
  simp only [quoted, List.length_append, List.length_cons, List.length_nil]
  omega

def Checks.string : Prop :=
  Library → Buffer → ∀ (s : Str) (t : String), RenderText.Bytes s t →
    (quoted t.toList).length ≤ 6 * s.val.length + 2 ∧
      Writes (quoted t.toList) (·.quoted s)

theorem string : Checks.string := by
  intro lib buffer s t text
  exact ⟨stringBound text, quote lib buffer s t.toList (encoding s t text)⟩

end
end Feelite.JsonUnicode

#print axioms Feelite.JsonUnicode.string
