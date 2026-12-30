import JsonRows

namespace Feelite.JsonFields

open JsonRows

open JsonLeaves

open Aeneas Aeneas.Std RenderExtract JsonExtract
open JsonExtract.json_wire (Writer Format)
open JsonExtract.json_interchange (write_value JsonError)
open JsonExtract.json_interchange.write_value.closure.Insts.CoreOpsFunctionFnTupleMut4WriterShared2StrShared5SliceU8Tuple (call)
open RenderExtract.value (Value Entry Collection)
open RenderExtract.alloc.rcs.arc (Arc)
open JsonWire (bytes unit atom)
open JsonNumbers (tagged)
open JsonLabels (tag)
open JsonUnicode (quoted)
open PublicClassificationSpecIndependent (Publishable signedValue Allowed)
open DecimalTextRenderingSpec (Plain)

noncomputable section

open JsonExtract.json_interchange (write_value_loop1 write_value_loop2)

def run (f : Format) (it : Cursor Entry) (w : Writer) : Run :=
  match f with
  | .Standard => write_value_loop2 it w f false
  | .Tagged => write_value_loop1 it w f true

def Fields (f : Format) (more : Bool) (xs : List Entry) (x : Fragment) :=
  ∀ it, Rows it more xs → Writes x (run f it)

theorem empty (f : Format) (more : Bool) : Fields f more [] (complete []) := by
  intro it h w _
  refine ⟨w, ?_, (List.append_nil _).symm⟩
  have endRow := done it h
  unfold advance at endRow
  cases f <;> simp only [run] <;> first | unfold write_value_loop1 | unfold write_value_loop2
  all_goals simp only [endRow, Std.bind_ok, Std.uncurry_apply_pair, complete]

def front (f : Format) (more : Bool) (k : Arc Str) (w : Writer) : Result Writer := do
  let a ← punct more 44#u8 w
  let b ← punct (tagged f) 91#u8 a
  let s ← alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global k
  let c ← b.quoted s
  c.put (unit (if tagged f then 44#u8 else 58#u8))

def keyBytes (f : Format) (more : Bool) (key : String) : List Nat :=
  comma more ++ (if tagged f then [91] else []) ++ quoted key.toList ++
    [if tagged f then 44 else 58]

theorem key (lib : Library) (f : Format) (more : Bool) (k : Arc Str) (s : String)
    (text : RenderText.Bytes k.val s) : Puts (keyBytes f more s) (front f more k) := by
  intro w room
  simp only [keyBytes, comma, List.length_append, List.length_cons, List.length_nil] at room
  obtain ⟨a, ha, ea⟩ := punctuation more 44#u8 w (by change _ + (if more then [44] else ([] : List Nat)).length ≤ _; omega)
  obtain ⟨b, hb, eb⟩ := punctuation (tagged f) 91#u8 a (by
    rw [ea, List.length_append]; simp; omega)
  obtain ⟨c, hc, ec⟩ := JsonUnicode.quote lib.unicode b k.val s.toList (JsonUnicode.encoding _ _ text)
    (by rw [eb, ea]; simp only [List.length_append]; simp; omega)
  obtain ⟨d, hd, ed⟩ := atom c (if tagged f then 44#u8 else 58#u8) (by
    rw [ec, eb, ea]; simp only [List.length_append]; simp; omega)
  refine ⟨d, ?_, ?_⟩
  · simp only [front, ha, hb, lib.view, hc, hd, Std.bind_ok]
  · rw [ed, ec, eb, ea]
    cases f <;> simp [keyBytes, comma, tagged]

theorem fieldStep (f : Format) (it t : Cursor Entry) (e : Entry) (more : Bool)
    (read : advance it = .ok (some (it.count, e), t)) (sep : (it.count != 0#usize) = more) :
    run f it =
      withChild (front f more e.name) (fun w => write_value w e.value f) (punct (tagged f) 93#u8)
        (run f t) := by
  funext w
  unfold advance at read
  cases f <;> simp only [run]
  case' Standard => conv => lhs; unfold write_value_loop2
  case' Tagged => conv => lhs; unfold write_value_loop1
  all_goals
    simp only [read, Std.bind_ok, Std.uncurry_apply_pair, sep, lift, withChild, front, punct, unit,
      tagged, Bool.false_eq_true, ite_false, ite_true, Std.bind_assoc]
    repeat' (congr 1; funext a)
    rcases a with ⟨r, b⟩
    cases r <;> simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
      Std.bind_ok, forward, run]

theorem field (lib : Library) (f : Format) (more : Bool) (e : Entry) {es s x y}
    (text : RenderText.Bytes e.name.val s) (first : ValueWrites f e.value x) (rest : Fields f true es y) :
    Fields f more (e :: es) (append (keyBytes f more s) x (closeBytes f) y) := by
  intro it h
  obtain ⟨t, read, later⟩ := JsonRows.next it h
  rw [fieldStep f it t e more read h.2.1]
  exact join (key lib f more e.name s text) first (punctuation (tagged f) 93#u8) (rest t later)

end
end Feelite.JsonFields
