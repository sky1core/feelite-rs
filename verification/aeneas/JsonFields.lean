import JsonRows

namespace Feelite.JsonFields

open Aeneas Aeneas.Std JsonExtract
open JsonLeaves JsonRows
open JsonExtract.json_wire (Writer Format)
open JsonExtract.json_interchange (write_value write_value_loop1 write_value_loop2)
open RenderExtract.value (Entry)
open JsonWire (Run returned followedBy unit atom concatenate)
open JsonNumbers (tagged)
open JsonUnicode (quoted)

noncomputable section

def left (f : Format) : U8 := if tagged f then 91#u8 else 123#u8
def right (f : Format) : U8 := if tagged f then 93#u8 else 125#u8

def run (f : Format) (it : Cursor Entry) (w : Writer) : Run :=
  if tagged f then write_value_loop1 it w f true else write_value_loop2 it w f false

def ending (f : Format) : List Nat := [(right f).val] ++ closeBytes f

def Fields (f : Format) (more : Bool) (xs : List Entry) (x : Fragment) :=
  ∀ it, Rows it more xs → Writes (closed x (ending f)) (run f it)

theorem empty (lib : Library) (f : Format) (more : Bool) : Fields f more [] (complete []) := by
  intro it h
  have writes := concatenate (atom lib.buffer (right f)) (closes lib f)
  unfold Writes closed complete append ending
  simp only [List.nil_append, List.append_nil]
  apply JsonWire.congr writes
  intro w
  have endRow := done it h
  unfold advance at endRow
  cases f
  · unfold run
    simp only [tagged, Bool.false_eq_true, ite_false]
    rw [write_value_loop2.eq_1]
    simp only [endRow, Std.bind_ok, Std.uncurry_apply_pair, lift, followedBy, unit, right, tagged,
      Bool.false_eq_true, ite_false, closeRun, returned]
    rfl
  · unfold run
    simp only [tagged, ↓reduceIte]
    rw [write_value_loop1.eq_1]
    simp only [endRow, Std.bind_ok, Std.uncurry_apply_pair, lift, followedBy, unit, right, tagged,
      ↓reduceIte, closeRun, returned]
    rfl

def separator (f : Format) : U8 := if tagged f then 44#u8 else 58#u8

def front (f : Format) (more : Bool) (s : Str) : Writer → Run :=
  followedBy (punct more 44#u8)
    (followedBy (punct (tagged f) 91#u8)
      (followedBy (·.quoted s) (·.put (unit (separator f)))))

def keyBytes (f : Format) (more : Bool) (key : String) : List Nat :=
  comma more ++ (if tagged f then [91] else []) ++ quoted key.toList ++ [(separator f).val]

theorem key (lib : Library) (f : Format) (more : Bool) (k : Str) (s : String)
    (h : RenderText.Bytes k s) : JsonWire.Writes (keyBytes f more s) (front f more k) := by
  have body := JsonUnicode.quote lib.unicode lib.buffer k s.toList (JsonUnicode.encoding _ _ h)
  simpa only [front, keyBytes, comma, List.append_assoc,
    show (44#u8).val = 44 from rfl, show (91#u8).val = 91 from rfl] using
    concatenate (punctuation lib more 44#u8)
      (concatenate (punctuation lib (tagged f) 91#u8) (concatenate body (atom lib.buffer (separator f))))

theorem fieldStep (lib : Library) (f : Format) (it t : Cursor Entry) (e : Entry) (more : Bool)
    (read : advance it = .ok (some (it.count, e), t)) (sep : (it.count != 0#usize) = more) :
    run f it =
      withChild (front f more e.name.val) (fun w => write_value w e.value f)
        (punct (tagged f) 93#u8) (run f t) := by
  funext w
  unfold advance at read
  simp only [withChild, front, JsonWire.followedBy_assoc_fun]
  cases f
  · unfold run
    simp only [tagged, Bool.false_eq_true, ite_false]
    rw [write_value_loop2.eq_1]
    cases more
    · have z : it.count = 0#usize := by simpa using sep
      simp [read, z, punct, followedBy, returned, unit, lift, separator, tagged,
        core.result.Result.Insts.CoreOpsTry.branch, lib.view]
      rfl
    · have nz : it.count ≠ 0#usize := by simpa using sep
      have z : it.count.val ≠ 0 := by simpa using nz
      simp [read, z, punct, followedBy, returned, unit, lift, separator, tagged,
        core.result.Result.Insts.CoreOpsTry.branch, lib.view]
      rfl
  · unfold run
    simp only [tagged, ↓reduceIte]
    rw [write_value_loop1.eq_1]
    cases more
    · have z : it.count = 0#usize := by simpa using sep
      simp [read, z, punct, followedBy, returned, unit, lift, separator, tagged,
        core.result.Result.Insts.CoreOpsTry.branch, lib.view]
      rfl
    · have nz : it.count ≠ 0#usize := by simpa using sep
      have z : it.count.val ≠ 0 := by simpa using nz
      simp [read, z, punct, followedBy, unit, lift, separator, tagged,
        core.result.Result.Insts.CoreOpsTry.branch, lib.view]
      rfl

theorem field (lib : Library) (f : Format) (more : Bool) (e : Entry) {es s x y}
    (text : RenderText.Bytes e.name.val s) (first : ValueWrites f e.value x) (rest : Fields f true es y) :
    Fields f more (e :: es) (append (keyBytes f more s) x (closeBytes f) y) := by
  intro it rows
  obtain ⟨t, read, moreRows⟩ := next it rows
  rw [fieldStep lib f it t e more read rows.2.1]
  exact join (key lib f more e.name.val s text) first (punctuation lib (tagged f) 93#u8) (rest t moreRows)

end
end Feelite.JsonFields
