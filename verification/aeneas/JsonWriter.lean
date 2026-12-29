import JsonCalls
import RenderText

namespace Feelite.JsonWire

open Aeneas Aeneas.Std
open JsonExtract.json_wire (Writer)
open feelite.number.decimal_text (PlainDecimal)

noncomputable section

def bytes (w : Writer) := w.output.val.map (fun b => b.val)

theorem put (w : Writer) (s : Slice U8)
    (h : (bytes w).length + s.val.length ≤ Usize.max) :
    ∃ out, w.put s = .ok out ∧ bytes out = bytes w ++ s.val.map (fun b => b.val) := by
  unfold Writer.put alloc.vec.Vec.extend_from_slice
  obtain ⟨copy, cloned, same, _⟩ := DivisionProof.checked (List.clone_spec
    (clone := core.clone.CloneU8.clone) (l := s.val) (fun x _ => rfl))
  have fits : w.output.length + s.length ≤ Usize.max := by simpa [bytes] using h
  rw [dite_eq_left fits, cloned, bind_tc_ok, Std.bind_ok]
  refine ⟨_, rfl, ?_⟩
  simp [bytes, alloc.vec.Vec.from_val, same]

def unit (b : U8) : Slice U8 := Array.to_slice (Array.make 1#usize [b])

theorem atom (w : Writer) (b : U8) (h : (bytes w).length + 1 ≤ Usize.max) :
    ∃ out, w.put (unit b) = .ok out ∧ bytes out = bytes w ++ [b.val] := by
  apply put
  exact h

theorem surround (w : Writer) (s : Slice U8)
    (room : (bytes w).length + s.val.length + 2 ≤ Usize.max) :
    ∃ w1 w2 w3, w.put (unit 34#u8) = .ok w1 ∧ w1.put s = .ok w2 ∧
      w2.put (unit 34#u8) = .ok w3 ∧
      bytes w3 = bytes w ++ [34] ++ s.val.map (fun b => b.val) ++ [34] := by
  obtain ⟨w1, h1, e1⟩ := atom w 34#u8 (by omega)
  obtain ⟨w2, h2, e2⟩ := put w1 s (by
    rw [e1]; simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  obtain ⟨w3, h3, e3⟩ := atom w2 34#u8 (by
    rw [e2, e1]; simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]; omega)
  refine ⟨w1, w2, w3, h1, h2, h3, ?_⟩
  rw [e3, e2, e1]
  rfl

theorem decimal (w : Writer) (d : PlainDecimal) (s : Slice U8)
    (hs : d.as_bytes = .ok s) (h : (bytes w).length + s.val.length + 2 ≤ Usize.max) :
    ∃ out, w.quoted_decimal d = .ok out ∧
      bytes out = bytes w ++ [34] ++ s.val.map (fun b => b.val) ++ [34] := by
  obtain ⟨w1, w2, w3, h1, h2, h3, eq⟩ := surround w s h
  refine ⟨w3, ?_, eq⟩
  unfold unit at h1 h3
  simp only [Writer.quoted_decimal, lift, Std.bind_ok, hs, h1, h2, h3]

end
end Feelite.JsonWire

namespace Feelite.JsonQuoted

open Aeneas Aeneas.Std
open JsonExtract
open JsonExtract.json_wire (Writer)
open JsonExtract.core.str.iter (CharIndices)
open JsonExtract.core.str.iter.CharIndices.Insts.CoreIterTraitsIteratorIteratorPairUsizeChar (next)
open JsonWire (bytes unit surround)

noncomputable section

def literal (k : Nat) : Prop :=
  32 ≤ k ∧ k < 128 ∧ k ≠ 34 ∧ k ≠ 92 ∧ k ≠ 60 ∧ k ≠ 62 ∧ k ≠ 38

inductive Scan : CharIndices → Nat → List Nat → Prop where
  | done {it it' pos} : next it = .ok (none, it') → Scan it pos []
  | step {it it' pos} {i : Usize} {c : Char} {tail} :
      next it = .ok (some (i, c), it') → i.val = pos → Scan it' (pos + 1) tail →
      Scan it pos (c.toNat :: tail)

structure Library : Prop where
  indices : ∀ s : Str, (∀ b ∈ s.val, b.val < 128) →
    ∃ it, core.str.Str.char_indices s = .ok it ∧ Scan it 0 (s.val.map (fun b => b.val))
  view : ∀ s : Str, (∀ b ∈ s.val, b.val < 128) → core.str.Str.as_bytes s = .ok s

private theorem avoids (i : Usize) (h : literal i.val) :
    i ≠ 34#usize ∧ i ≠ 92#usize ∧ i ≠ 8#usize ∧ i ≠ 12#usize ∧ i ≠ 10#usize ∧
    i ≠ 13#usize ∧ i ≠ 9#usize ∧ i ≠ 60#usize ∧ i ≠ 62#usize ∧ i ≠ 38#usize ∧
    i ≠ 8232#usize ∧ i ≠ 8233#usize ∧ ¬i ≤ 31#usize := by
  unfold literal at h
  scalar_tac

theorem pass (w : Writer) (s : Str) (start : Usize) {it : CharIndices} {pos : Nat}
    {codes : List Nat} (scan : Scan it pos codes) (safe : ∀ k ∈ codes, literal k) :
    Writer.quoted_loop it w s start = .ok (w, start) := by
  induction scan with
  | done done =>
    rw [Writer.quoted_loop.eq_1]
    simp only [done, Std.uncurry_apply_pair, Std.bind_ok]
  | @step it it' pos i c tail step _ _ ih =>
    have hc := safe c.toNat (by simp)
    have fits : c.toNat ≤ Usize.max := by have small := hc.2.1; scalar_tac
    let k := Usize.ofNatCore c.toNat (by scalar_tac)
    have cast : codepoint c = .ok k := by rfl
    obtain ⟨n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13⟩ := avoids k hc
    rw [Writer.quoted_loop.eq_1]
    simp only [step, Std.uncurry_apply_pair, Std.bind_ok, cast, n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12,n13,
      ite_false]
    exact ih (fun v hv => safe v (by simp [hv]))

theorem whole (s : Slice U8) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      s { start := 0#usize } = .ok s := by
  obtain ⟨t, run, eq, _⟩ := DivisionProof.checked
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨0#usize⟩ s (by simp))
  have same : t = s := by apply Slice.ext; simpa using eq
  rw [same] at run
  exact run

theorem quote (lib : Library) (w : Writer) (s : Str)
    (safe : ∀ k ∈ s.val.map (fun b => b.val), literal k)
    (room : (bytes w).length + s.val.length + 2 ≤ Usize.max) :
    ∃ out, w.quoted s = .ok out ∧
      bytes out = bytes w ++ [34] ++ s.val.map (fun b => b.val) ++ [34] := by
  have ascii : ∀ b ∈ s.val, b.val < 128 :=
    fun b hb => (safe _ (List.mem_map_of_mem (f := fun b => b.val) hb)).2.1
  obtain ⟨it, start, scan⟩ := lib.indices s ascii
  obtain ⟨w1, w2, w3, h1, h2, h3, eq⟩ := surround w s room
  refine ⟨w3, ?_, eq⟩
  unfold unit at h1 h3
  simp only [Writer.quoted, lift, h1, start, pass _ _ _ scan safe, lib.view s ascii,
    Std.uncurry_apply_pair, Std.bind_ok, whole]
  erw [Std.bind_ok, h2, Std.bind_ok, h3]

end
end Feelite.JsonQuoted

namespace Feelite.JsonLabels

open Aeneas Aeneas.Std
open JsonExtract
open JsonExtract.json_wire (Writer Format VERSION)
open JsonExtract.json_interchange.write_value.closure.Insts.CoreOpsFunctionFnTupleMut4WriterShared2StrShared5SliceU8Tuple (call)
open JsonWire (unit atom bytes)

noncomputable section

def tag (s : List Nat) := [91, 34] ++ s ++ [34, 44]

def version := [102, 101, 101, 108, 105, 116, 101, 47, 118, 49]
def number := [110, 117, 109, 98, 101, 114]

theorem label (lib : JsonQuoted.Library) (w : Writer) (s : Str) (codes : List Nat)
    (eq : s.val.map (fun b => b.val) = codes)
    (safe : ∀ k ∈ codes, JsonQuoted.literal k)
    (room : (bytes w).length + codes.length + 4 ≤ Usize.max) :
    ∃ w1 w2 w3, w.put (unit 91#u8) = .ok w1 ∧ w1.quoted s = .ok w2 ∧
      w2.put (unit 44#u8) = .ok w3 ∧ bytes w3 = bytes w ++ tag codes := by
  obtain ⟨w1, h1, e1⟩ := atom w 91#u8 (by omega)
  obtain ⟨w2, h2, e2⟩ := JsonQuoted.quote lib w1 s (by rw [eq]; exact safe) (by
    rw [e1]; rw [← eq, List.length_map] at room
    simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  obtain ⟨w3, h3, e3⟩ := atom w2 44#u8 (by
    rw [e2, eq, e1]; simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  refine ⟨w1, w2, w3, h1, h2, h3, ?_⟩
  rw [e3, e2, e1, eq]
  simp only [tag, List.append_assoc, List.cons_append, List.nil_append]
  rfl

theorem beginNumber (lib : JsonQuoted.Library) (w : Writer) (h : (bytes w).length + 10 ≤ Usize.max) :
    ∃ out, call true (w, toStr "number", unit 44#u8) = .ok out ∧
      bytes out = bytes w ++ tag number := by
  obtain ⟨w1, w2, w3, h1, h2, h3, e3⟩ := label lib w (toStr "number") number (by decide +kernel)
    (by simp [number, JsonQuoted.literal]) (by simpa [number, Nat.add_assoc] using h)
  refine ⟨w3, ?_, e3⟩
  unfold unit at *
  simp only [call, lift, Std.uncurry_apply_pair, Std.bind_ok, ↓reduceIte, h1, h2, h3]

theorem envelope (lib : JsonQuoted.Library) (w : Writer) (h : bytes w = []) :
    ∃ w1 w2 w3, w.put (unit 91#u8) = .ok w1 ∧ w1.quoted VERSION = .ok w2 ∧
      w2.put (unit 44#u8) = .ok w3 ∧ bytes w3 = tag version := by
  have eq : VERSION.val.map (fun b => b.val) = version := by rw [VERSION]; decide +kernel
  simpa [h] using label lib w VERSION version eq (by simp [version, JsonQuoted.literal]) (by
    rw [h]; simp only [version, List.length_nil, List.length_cons]; scalar_tac)

end
end Feelite.JsonLabels
