import JsonFields

namespace Feelite.JsonContainers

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

open JsonExtract.json_interchange (write_value_loop0 write_value_loop1 write_value_loop2)

def listTag := [108, 105, 115, 116]
def contextTag := [99, 111, 110, 116, 101, 120, 116]

def opening (f : Format) (s : Str) (n : U8) (w : Writer) : Result Writer := do
  let a ← call (tagged f) (w, s, unit 44#u8)
  a.put (unit n)

def closing (f : Format) (n : U8) (w : Writer) : Result Writer := do
  let a ← w.put (unit n)
  punct (tagged f) 93#u8 a

def finish (w : Writer) : Run := .ok (.Ok (), w)

def enclose (f : Format) (label : List Nat) (left right : Nat) (x : Fragment) :=
  append (introBytes f label ++ [left]) x ([right] ++ closeBytes f) (complete [])

theorem wrapper (lib : Library) (f : Format) (s : Str) (label : List Nat) (l r : U8)
    (eq : JsonEscape.raw s = label) (safe : ∀ k ∈ label, JsonQuoted.literal k)
    {x child} (writes : Writes x child) :
    Writes (enclose f label l.val r.val x) (withChild (opening f s l) child (closing f r) finish) := by
  refine join ?_ writes ?_ ?_
  · intro w room
    rw [List.length_append, List.length_cons, List.length_nil] at room
    obtain ⟨a, ha, ea⟩ := beginTag lib f w s label eq safe (by omega)
    obtain ⟨b, hb, eb⟩ := atom a l (by rw [ea, List.length_append]; omega)
    exact ⟨b, by simp only [opening, ha, Std.bind_ok, hb], by rw [eb, ea, List.append_assoc]⟩
  · intro w room
    rw [List.length_append, List.length_cons, List.length_nil] at room
    obtain ⟨a, ha, ea⟩ := atom w r (by omega)
    have hp : Puts (closeBytes f) (punct (tagged f) 93#u8) := punctuation (tagged f) 93#u8
    obtain ⟨b, hb, eb⟩ := hp a (by rw [ea, List.length_append, List.length_cons, List.length_nil]; omega)
    exact ⟨b, by simp only [closing, ha, Std.bind_ok, hb], by rw [eb, ea, List.append_assoc]⟩
  · exact fun w _ => ⟨w, rfl, (List.append_nil _).symm⟩

theorem list (lib : Library) (f : Format) (c : Collection Value) {x}
    (rows : Items f false c.rows.val.rows.val x) :
    ValueWrites f (.List c) (enclose f listTag 91 93 x) := by
  obtain ⟨s, view, h⟩ := start lib c
  have runs := wrapper lib f (toStr "list") listTag 91#u8 93#u8 (by unfold JsonEscape.raw; decide +kernel)
    (by simp [listTag, JsonQuoted.literal]) (rows _ h)
  suffices eq : (fun w => write_value w (.List c) f) =
      withChild (opening f (toStr "list") 91#u8) (fun w => write_value_loop0 (initial s) w f)
        (closing f 93#u8) finish by
    unfold ValueWrites
    rw [eq]
    exact runs
  funext w
  conv => lhs; unfold write_value
  simp only [JsonNumbers.format, lift, view, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default, core.iter.traits.iterator.Iterator.enumerate.default,
    Std.bind_ok, withChild, opening, closing, punct, finish, unit, initial, Std.bind_assoc]
  repeat' (congr 1; funext a)
  rcases a with ⟨r, b⟩
  cases r <;> simp only [Std.uncurry_apply_pair]
  cases f <;> simp only [tagged, Bool.false_eq_true, ite_false, ite_true, Std.bind_ok]

def left (f : Format) : U8 := if tagged f then 91#u8 else 123#u8
def right (f : Format) : U8 := if tagged f then 93#u8 else 125#u8

theorem context (lib : Library) (f : Format) (c : Collection Entry) {x}
    (rows : JsonFields.Fields f false c.rows.val.rows.val x) :
    ValueWrites f (.Context c) (enclose f contextTag (left f).val (right f).val x) := by
  obtain ⟨s, view, h⟩ := start lib c
  have runs := wrapper lib f (toStr "context") contextTag (left f) (right f)
    (by unfold JsonEscape.raw; decide +kernel) (by simp [contextTag, JsonQuoted.literal]) (rows _ h)
  suffices eq : (fun w => write_value w (.Context c) f) =
      withChild (opening f (toStr "context") (left f)) (JsonFields.run f (initial s))
        (closing f (right f)) finish by
    unfold ValueWrites
    rw [eq]
    exact runs
  funext w
  conv => lhs; unfold write_value
  cases f
  all_goals
    simp only [JsonNumbers.format, tagged, Bool.false_eq_true, ite_false, ite_true, lift, view,
      core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default, Std.bind_ok, withChild, opening, closing,
      punct, finish, unit, initial, Std.bind_assoc, left, right, JsonFields.run]
    repeat' (congr 1; funext a)
    rcases a with ⟨r, b⟩
    cases r <;> simp only [Std.uncurry_apply_pair]

end
end Feelite.JsonContainers
