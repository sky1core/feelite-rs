import JsonFields

namespace Feelite.JsonContainers

open Aeneas Aeneas.Std JsonExtract
open JsonRows JsonLeaves
open JsonExtract.json_wire (Format)
open JsonExtract.json_interchange (write_value write_value_loop0)
open RenderExtract.value (Value Entry Collection)
open JsonWire (unit atom followedBy concatenate)
open JsonNumbers (tagged)

noncomputable section

def listTag := [108, 105, 115, 116]
def contextTag := [99, 111, 110, 116, 101, 120, 116]

def enclose (f : Format) (label : List Nat) (left right : Nat) (x : Fragment) :=
  append (introBytes f label ++ [left]) x ([right] ++ closeBytes f) (complete [])

theorem wrapper (f : Format) (label : List Nat) (l r : U8) {x pre child}
    (openRun : JsonWire.Writes (introBytes f label ++ [l.val]) pre)
    (writes : Writes (closed x ([r.val] ++ closeBytes f)) child) :
    Writes (enclose f label l.val r.val x) (followedBy pre child) := by
  have run := follows (x := complete (introBytes f label ++ [l.val])) openRun writes
  have eq : append [] (complete (introBytes f label ++ [l.val])) [] (closed x ([r.val] ++ closeBytes f)) =
      enclose f label l.val r.val x := by
    rcases x with ⟨d, r⟩
    cases r <;> simp [append, closed, complete, enclose, List.append_assoc]
  rwa [eq] at run

theorem list (lib : Library) (f : Format) (c : Collection Value) {x}
    (rows : Items f false c.rows.val.rows.val x) :
    ValueWrites f (.List c) (enclose f listTag 91 93 x) := by
  obtain ⟨s, view, h⟩ := start lib c
  have tag := JsonNumbers.beginTag lib.ascii lib.buffer f (toStr "list") listTag
    (by decide +kernel) (by simp [listTag, JsonQuoted.literal])
  have run := wrapper f listTag 91#u8 93#u8 (concatenate tag (atom lib.buffer 91#u8)) (rows _ h)
  apply JsonWire.congr run
  intro w
  rw [JsonWire.followedBy_assoc]
  unfold write_value JsonNumbers.tagRun followedBy unit initial
  simp only [JsonNumbers.format, lift, view, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, Std.bind_ok]
  rfl

abbrev left := JsonFields.left
abbrev right := JsonFields.right

theorem context (lib : Library) (f : Format) (c : Collection Entry) {x}
    (rows : JsonFields.Fields f false c.rows.val.rows.val x) :
    ValueWrites f (.Context c) (enclose f contextTag (left f).val (right f).val x) := by
  obtain ⟨s, view, h⟩ := start lib c
  have tag := JsonNumbers.beginTag lib.ascii lib.buffer f (toStr "context") contextTag
    (by decide +kernel) (by simp [contextTag, JsonQuoted.literal])
  have run := wrapper f contextTag (left f) (right f) (concatenate tag (atom lib.buffer (left f))) (rows _ h)
  apply JsonWire.congr run
  intro w
  rw [JsonWire.followedBy_assoc]
  cases f <;>
    unfold write_value JsonNumbers.tagRun followedBy unit initial JsonFields.run <;>
    simp only [JsonNumbers.format, tagged, JsonFields.left, lift, view, core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default, Std.bind_ok, Bool.false_eq_true, ite_false] <;>
    rfl

end
end Feelite.JsonContainers
