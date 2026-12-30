import JsonEscape

namespace Feelite.JsonUnicode

open JsonEscape

open Aeneas Aeneas.Std JsonExtract
open JsonExtract.json_wire (Writer)
open JsonExtract.core.str.iter (CharIndices)
open JsonExtract.core.str.iter.CharIndices.Insts.CoreIterTraitsIteratorIteratorPairUsizeChar (next)
open JsonWire (bytes put atom unit)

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

def Deferred (s : Str) (run : Result (Writer × Usize)) (out : List Nat) : Prop :=
  ∃ w j, run = .ok (w, j) ∧ j.val ≤ s.val.length ∧ bytes w ++ (raw s).drop j.val = out

theorem write (w : Writer) (s : Slice U8) (p : List Nat) (eq : raw s = p)
    (room : (bytes w).length + p.length ≤ Usize.max) :
    ∃ a, w.put s = .ok a ∧ bytes a = bytes w ++ p := by
  subst p
  exact put w s (by simpa [raw] using room)

theorem emit (lib : Library) (it : CharIndices) (w : Writer) (s : Str) (start i : Usize)
    (c : Char) (e : Slice U8) (p codes tail : List Nat)
    (view : core.str.Str.as_bytes s = .ok s) (eq : raw e = codes)
    (first : start.val ≤ s.val.length) (pos : start.val + p.length = i.val)
    (part : (raw s).drop start.val = p ++ utf8 c ++ tail)
    (room : (bytes w).length + p.length + codes.length ≤ Usize.max) :
    ∃ a j, flush it w s start i c e = Writer.quoted_loop it a s j ∧
      bytes a = bytes w ++ p ++ codes ∧ j.val = i.val + c.utf8Size ∧
      j.val ≤ s.val.length ∧ (raw s).drop j.val = tail := by
  have length := congrArg List.length part
  simp only [List.length_drop, List.length_append, raw, utf8, List.length_map,
    String.length_utf8EncodeChar] at length
  have fits : i.val + c.utf8Size ≤ s.val.length := by omega
  rw [List.append_assoc] at part
  obtain ⟨b, cutRun, vals⟩ := cut s start i p _ pos (by omega) part
  obtain ⟨u, wu, bu⟩ := write w b p vals (by omega)
  obtain ⟨v, wv, bv⟩ := write u e codes eq (by rw [bu, List.length_append]; exact room)
  obtain ⟨n, hn, width⟩ := lib.width c
  have max : s.val.length ≤ Usize.max := by scalar_tac
  obtain ⟨j, add, hj⟩ := DivisionProof.checked (Usize.add_spec (x := i) (y := n) (by omega))
  rw [width] at hj
  refine ⟨v, j, ?_, by rw [bv, bu], hj, by omega, ?_⟩
  · unfold flush
    erw [view, Std.bind_ok, cutRun, Std.bind_ok, wu, Std.bind_ok, wv, Std.bind_ok, hn, Std.bind_ok,
      add, Std.bind_ok]
  · rw [← List.append_assoc] at part
    have off : j.val = start.val + (p ++ utf8 c).length := by
      simp only [List.length_append, utf8, List.length_map, String.length_utf8EncodeChar]
      omega
    rw [off, ← List.drop_drop, part, List.drop_left]

theorem pass (lib : Library) (s : Str) (view : core.str.Str.as_bytes s = .ok s)
    {it : CharIndices} {pos : Nat} {cs : List Char} (scan : Scan it pos cs)
    (w : Writer) (start : Usize) (p : List Nat) (first : start.val ≤ s.val.length)
    (off : start.val + p.length = pos)
    (part : (raw s).drop start.val = p ++ cs.flatMap utf8)
    (room : (bytes w).length + p.length + (cs.flatMap spell).length ≤ Usize.max) :
    Deferred s (Writer.quoted_loop it w s start) (bytes w ++ p ++ cs.flatMap spell) := by
  induction scan generalizing w start p with
  | done h =>
    refine ⟨w, start, ?_, first, ?_⟩
    · rw [Writer.quoted_loop.eq_1]
      simp only [h, Std.uncurry_apply_pair, Std.bind_ok]
    · simp only [part, List.flatMap_nil, List.append_nil]
  | @step it it' pos i c tail read atPos _ ih =>
    have run := JsonEscape.step w s start read
    simp only [List.flatMap_cons] at part room ⊢
    have here : start.val + p.length = i.val := off.trans atPos.symm
    unfold Selected at run
    cases h : escape c.toNat with
    | none =>
      simp only [h] at run
      simp only [spell, h, Option.getD_none] at room ⊢
      rw [run, List.append_assoc (bytes w), ← List.append_assoc p, ← List.append_assoc]
      apply ih w start (p ++ utf8 c) first
      · rw [List.length_append, utf8, List.length_map, String.length_utf8EncodeChar]
        omega
      · rw [List.append_assoc]
        exact part
      · rw [List.length_append] at room ⊢
        exact (by omega)
    | some codes =>
      simp only [h] at run
      obtain ⟨e, result, eq⟩ := run
      simp only [spell, h, Option.getD_some, List.length_append] at room ⊢
      rw [← List.append_assoc] at part
      obtain ⟨a, j, go, ba, hj, fits, suffix⟩ :=
        emit lib it' w s start i c e p codes _ view eq first here part (by omega)
      have done := ih a j [] fits (by simp only [List.length_nil]; omega) suffix (by
        rw [ba, List.length_append, List.length_append, List.length_nil]
        omega)
      rw [result, go]
      simpa only [ba, List.append_nil, List.append_assoc] using done

def quoted (cs : List Char) := [34] ++ cs.flatMap spell ++ [34]

theorem quote (lib : Library) (w : Writer) (s : Str) (cs : List Char)
    (text : raw s = cs.flatMap utf8)
    (room : (bytes w).length + (quoted cs).length ≤ Usize.max) :
    ∃ out, w.quoted s = .ok out ∧ bytes out = bytes w ++ quoted cs := by
  simp only [quoted, List.length_append, List.length_cons, List.length_nil] at room
  obtain ⟨it, indices, scan⟩ := lib.indices s cs text
  have view := lib.view s cs text
  obtain ⟨a, first, start⟩ := atom w 34#u8 (by omega)
  obtain ⟨b, j, run, ok, out⟩ := pass lib s view scan a 0#usize [] (by simp) rfl
    (by simp [text]) (by
      rw [start]; simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  obtain ⟨t, suffix, tail⟩ := rest s j ok
  simp only [List.append_nil, start] at out
  have len := congrArg List.length out
  simp only [List.length_append, List.length_cons, List.length_nil] at len
  obtain ⟨d, putRun, recorded⟩ := write b t _ tail (by omega)
  rw [out] at recorded
  obtain ⟨z, last, final⟩ := atom d 34#u8 (by
    rw [recorded]; simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  refine ⟨z, ?_, ?_⟩
  · unfold unit at first last
    simp only [Writer.quoted, lift, first, indices, run, view, Std.uncurry_apply_pair, Std.bind_ok]
    erw [Std.bind_ok, suffix, Std.bind_ok, putRun, Std.bind_ok, last]
  · simp only [final, recorded, quoted, List.append_assoc]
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
  Library → ∀ (w : Writer) (s : Str) (t : String), RenderText.Bytes s t →
    (bytes w).length + 6 * s.val.length + 2 ≤ Usize.max →
    (quoted t.toList).length ≤ 6 * s.val.length + 2 ∧
      ∃ out, w.quoted s = .ok out ∧ bytes out = bytes w ++ quoted t.toList

theorem string : Checks.string := by
  intro lib w s t text room
  have eq := encoding s t text
  have fits := stringBound text
  exact ⟨fits, quote lib w s t.toList eq (by omega)⟩

end
end Feelite.JsonUnicode

#print axioms Feelite.JsonUnicode.string
