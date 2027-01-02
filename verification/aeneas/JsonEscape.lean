import JsonWriter

namespace Feelite.JsonEscape

open Aeneas Aeneas.Std JsonExtract
open JsonExtract.json_wire (Writer)
open JsonExtract.core.str.iter (CharIndices)
open JsonExtract.core.str.iter.CharIndices.Insts.CoreIterTraitsIteratorIteratorPairUsizeChar (next)
open JsonWire (bytes put atom unit)

noncomputable section

def hex (n : Nat) := if n < 10 then 48 + n else 87 + n

def unicode (k : Nat) := [92, 117, hex (k / 4096), hex (k / 256 % 16), hex (k / 16 % 16), hex (k % 16)]

def escape (k : Nat) : Option (List Nat) :=
  if k = 34 then some [92, 34]
  else if k = 92 then some [92, 92]
  else if k = 8 then some [92, 98]
  else if k = 12 then some [92, 102]
  else if k = 10 then some [92, 110]
  else if k = 13 then some [92, 114]
  else if k = 9 then some [92, 116]
  else if k = 60 then some (unicode 60)
  else if k = 62 then some (unicode 62)
  else if k = 38 then some (unicode 38)
  else if k = 8232 then some (unicode 8232)
  else if k = 8233 then some (unicode 8233)
  else if k ≤ 31 then some (unicode k)
  else none

theorem digit (i : Usize) (hi : i.val < 16) :
    ∃ b, Writer.quoted.HEX.index_usize i = .ok b ∧ b.val = hex i.val := by
  have tab : ∀ n : Fin 16, (Writer.quoted.HEX.val.map (fun b => b.val))[n.val]'(by simp) = hex n.val := by
    simp only [Writer.quoted.HEX, Array.make_val, List.map_cons, List.map_nil]
    decide
  obtain ⟨b, run, val⟩ := DivisionProof.checked (Array.index_usize_spec Writer.quoted.HEX i (by simpa using hi))
  refine ⟨b, run, ?_⟩
  rw [val]
  simpa only [List.getElem_map] using tab ⟨i.val, hi⟩

theorem control (k : Usize) (small : k.val ≤ 31) :
    ∃ (i : Usize) (a b : U8), k >>> 4#i32 = .ok i ∧
      Writer.quoted.HEX.index_usize i = .ok a ∧
      Writer.quoted.HEX.index_usize (k &&& 15#usize) = .ok b ∧
      [92, 117, 48, 48, a.val, b.val] = unicode k.val := by
  obtain ⟨i, shift, hi, _⟩ := DivisionProof.checked
    (UScalar.ShiftRight_IScalar_spec k 4#i32 (by decide) (by
      rw [UScalarTy.Usize_numBits_eq]; rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide))
  rw [Nat.shiftRight_eq_div_pow] at hi
  change i.val = k.val / 16 at hi
  have low : (k &&& 15#usize).val = k.val % 16 := Nat.and_two_pow_sub_one_eq_mod k.val 4
  obtain ⟨a, high, ha⟩ := digit i (by omega)
  obtain ⟨b, lower, hb⟩ := digit (k &&& 15#usize) (by omega)
  refine ⟨i, a, b, shift, high, lower, ?_⟩
  rw [ha, hb, hi, low, unicode, show k.val / 4096 = 0 by omega, show k.val / 256 = 0 by omega,
    Nat.mod_eq_of_lt (show k.val / 16 < 16 by omega)]
  rfl

def raw (s : Slice U8) := s.val.map (fun b => b.val)

def flush (it : CharIndices) (w : Writer) (s : Str) (start i : Usize) (c : Char) (e : Slice U8) :
    JsonWire.Run := do
  let a ← core.str.Str.as_bytes s
  let b ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) a ⟨start, i⟩
  JsonWire.followedBy (·.put b) (JsonWire.followedBy (·.put e) (fun v => do
    let n ← core.char.methods.Char.len_utf8 c
    let j ← i + n
    Writer.quoted_loop it v s j)) w

def Selected (it : CharIndices) (s : Str) (start i : Usize) (c : Char)
    (run : Writer → JsonWire.Run) (escaped : Option (List Nat)) : Prop :=
  match escaped with
  | none => ∀ w, run w = Writer.quoted_loop it w s start
  | some codes => ∃ e, (∀ w, run w = flush it w s start i c e) ∧ raw e = codes

private theorem selectBranch {it s start i c} {p : Prop} [Decidable p] {a b x y}
    (yes : p → Selected it s start i c a x)
    (no : Selected it s start i c b y) :
    Selected it s start i c (fun w => if p then a w else b w) (if p then x else y) := by
  by_cases h : p
  · simpa only [ite_eq_left h] using yes h
  · simpa only [ite_eq_right h] using no

theorem step (s : Str) (start : Usize) {it it' : CharIndices} {i : Usize} {c : Char}
    (read : next it = .ok (some (i, c), it')) :
    Selected it' s start i c (fun w => Writer.quoted_loop it w s start) (escape c.toNat) := by
  obtain ⟨k, cast, val⟩ : ∃ k : Usize, codepoint c = .ok k ∧ k.val = c.toNat := ⟨_, rfl, rfl⟩
  conv in (fun w => Writer.quoted_loop it w s start) =>
    intro w
    rw [Writer.quoted_loop.eq_1]
  rw [← val, escape]
  simp only [read, Std.uncurry_apply_pair, Std.bind_ok, cast, lift, UScalar.eq_equiv, UScalar.le_equiv]
  iterate 12
    apply selectBranch
    · exact fun _ => ⟨_, fun _ => rfl, rfl⟩
  refine selectBranch ?_ (fun _ => rfl)
  intro small
  obtain ⟨j, a, b, shift, high, low, digits⟩ := control k small
  unfold Writer.quoted.HEX at high low
  simp only [shift, high, low, Std.bind_ok]
  exact ⟨_, fun _ => rfl, digits⟩

end
end Feelite.JsonEscape
