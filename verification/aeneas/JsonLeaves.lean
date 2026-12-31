import JsonUnicode
import JsonNumbers
import RenderSpelling

namespace Feelite.JsonLeaves

open Aeneas Aeneas.Std RenderExtract JsonExtract
open JsonExtract.json_wire (Writer Format)
open JsonExtract.json_interchange (write_value)
open JsonExtract.json_interchange.write_value.closure.Insts.CoreOpsFunctionFnTupleMut4WriterShared2StrShared5SliceU8ResultTupleWireError (call)
open RenderExtract.value (Value)
open RenderExtract.alloc.rcs.arc (Arc)
open JsonWire (bytes unit atom returned followedBy concatenate)
open JsonNumbers (tagged)
open JsonLabels (tag)
open JsonUnicode (quoted)
open PublicClassificationSpecIndependent (Publishable signedValue Allowed)
open DecimalTextRenderingSpec (Plain)
open RestatementView (stored IsNarrow WideReads)
open private read_domain from DecimalTextRenderingHost

noncomputable section

structure Library : Prop where
  ascii : JsonQuoted.Library
  unicode : JsonUnicode.Library
  buffer : JsonWire.Buffer
  view : ∀ {α : Type} (a : Arc α),
    alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global a = .ok a.val

open JsonWire (Reply Run)

structure Fragment where
  data : List Nat
  reply : Reply

def complete (data : List Nat) : Fragment := ⟨data, .Ok ()⟩

def Writes (x : Fragment) (run : Writer → Run) : Prop :=
  JsonWire.Executes x.data x.reply run

def ValueWrites (f : Format) (v : Value) (x : Fragment) :=
  Writes x (fun w => write_value w v f)

abbrev introBytes := JsonNumbers.tagBytes
abbrev closeBytes := JsonNumbers.closeBytes

def closeRun (f : Format) (w : Writer) : Run :=
  if tagged f then followedBy (·.put (unit 93#u8)) (returned (.Ok ())) w else returned (.Ok ()) w

theorem closes (lib : Library) (f : Format) : JsonWire.Writes (closeBytes f) (closeRun f) := by
  cases f
  · exact JsonWire.returns (.Ok ())
  · exact JsonWire.congr (atom lib.buffer 93#u8) (fun w => (JsonWire.followedBy_return (·.put (unit 93#u8)) w).symm)

def numeric (f : Format) (codes : List Nat) :=
  if tagged f then tag JsonLabels.number ++ [34] ++ codes ++ [34, 93] else codes

theorem number (lib : Library) (c : DecimalTextRenderingPremises.Contracts) (f : Format)
    (n : feelite.number.Number) (codes : List Nat) (valid : Allowed (signedValue (stored n).1) (stored n).2)
    (reads : IsNarrow n ∨ WideReads)
    (ok : Publishable (signedValue (stored n).1)) (plain : Plain (signedValue (stored n).1) codes) :
    ValueWrites f (.Number n) (complete (numeric f codes)) := by
  obtain ⟨xs, out, s, correct, digits, view, eq, _⟩ := JsonNumbers.public_bytes c n reads ok
  rw [DecimalTextRenderingMath.plain_unique plain correct, ← eq]
  have domain := (read_domain n (fun wide => reads.resolve_left wide)).trans
    (congrArg Result.ok (PublicClassificationSpecIndependent.allowed_publishable _ _ ok valid))
  have run := JsonNumbers.rendered n out domain digits
  cases f
  · exact JsonNumbers.standard lib.buffer n out s run view
  · exact JsonNumbers.wrapped lib.ascii lib.buffer n out s run view

theorem rejected (lib : Library) (f : Format) (n : feelite.number.Number)
    (d : feelite.number.render_segments.DigitDomain)
    (reads : IsNarrow n ∨ WideReads) (bad : (stored n).2 = .Err d) :
    ValueWrites f (.Number n) ⟨introBytes f JsonLabels.number, .Err (.NumberFormat d)⟩ := by
  have domain := (read_domain n (fun wide => reads.resolve_left wide)).trans (congrArg Result.ok bad)
  exact JsonNumbers.rejected lib.ascii lib.buffer n d f domain

def stringTag := [115, 116, 114, 105, 110, 103]

def stringBytes (f : Format) (x : String) :=
  introBytes f stringTag ++ quoted x.toList ++ closeBytes f

theorem string (lib : Library) (f : Format) (a : Arc Str) (x : String)
    (text : RenderText.Bytes a.val x) : ValueWrites f (.String a) (complete (stringBytes f x)) := by
  have first := JsonNumbers.beginTag lib.ascii lib.buffer f (toStr "string") stringTag
    (by decide +kernel) (by simp [stringTag, JsonQuoted.literal])
  have middle := JsonUnicode.quote lib.unicode lib.buffer a.val x.toList (JsonUnicode.encoding _ _ text)
  have h := concatenate first (concatenate middle (closes lib f))
  unfold ValueWrites Writes complete stringBytes
  simp only [List.append_assoc]
  apply JsonWire.congr h
  intro w
  unfold write_value JsonNumbers.tagRun followedBy closeRun unit
  simp only [JsonNumbers.format, lift, Std.bind_ok, lib.view]
  rfl

def nullBytes (f : Format) : List Nat :=
  if tagged f then [91, 34, 110, 117, 108, 108, 34, 93] else [110, 117, 108, 108]

theorem null (lib : Library) (f : Format) :
    ValueWrites f .Null (complete (nullBytes f)) := by
  cases f with
  | Standard =>
    let s := Array.to_slice (Array.make 4#usize [110#u8, 117#u8, 108#u8, 108#u8])
    apply JsonWire.congr (JsonWire.put lib.buffer s)
    intro w
    have eq := JsonWire.followedBy_return (·.put s) w
    refine eq.symm.trans ?_
    unfold write_value followedBy returned s
    simp only [JsonNumbers.format, tagged, lift, Std.bind_ok, Bool.false_eq_true, ite_false]
    rfl
  | Tagged =>
    have final : JsonWire.Writes [93] (followedBy (·.put (unit 93#u8)) (returned (.Ok ()))) :=
      JsonWire.congr (atom lib.buffer 93#u8) (fun w =>
        (JsonWire.followedBy_return (·.put (unit 93#u8)) w).symm)
    have codes : (toStr "null").val.map (fun b => b.val) = [110, 117, 108, 108] := by decide +kernel
    have q := JsonQuoted.quote lib.ascii lib.buffer (toStr "null") (by rw [codes]; simp [JsonQuoted.literal])
    have h := concatenate (atom lib.buffer 91#u8) (concatenate q final)
    rw [codes] at h
    change JsonWire.Writes (nullBytes .Tagged) _ at h
    apply JsonWire.congr h
    intro w
    let head := call true (w, toStr "null", unit 93#u8)
    have eq := JsonWire.followedBy_return (fun w => call true (w, toStr "null", unit 93#u8)) w
    unfold write_value
    simp only [JsonNumbers.format, tagged, lift, Std.bind_ok, ↓reduceIte]
    trans head
    · unfold head call followedBy unit returned
      simp only [lift, Std.uncurry_apply_pair, Std.bind_ok, ↓reduceIte]
      rfl
    · refine eq.symm.trans ?_
      rfl

def booleanTag := [98, 111, 111, 108, 101, 97, 110]

def word (b : Bool) : List Nat :=
  if b then [116, 114, 117, 101] else [102, 97, 108, 115, 101]

def payload (b : Bool) : Slice U8 :=
  if b then Array.to_slice (Array.make 4#usize [116#u8, 114#u8, 117#u8, 101#u8])
  else Array.to_slice (Array.make 5#usize [102#u8, 97#u8, 108#u8, 115#u8, 101#u8])

def booleanBytes (f : Format) (b : Bool) :=
  introBytes f booleanTag ++ word b ++ closeBytes f

theorem boolean (lib : Library) (f : Format) (b : Bool) :
    ValueWrites f (.Boolean b) (complete (booleanBytes f b)) := by
  have first := JsonNumbers.beginTag lib.ascii lib.buffer f (toStr "boolean") booleanTag
    (by decide +kernel) (by simp [booleanTag, JsonQuoted.literal])
  have middle : JsonWire.Writes (word b) (·.put (payload b)) := by
    cases b
    · exact JsonWire.put lib.buffer (payload false)
    · exact JsonWire.put lib.buffer (payload true)
  have h := concatenate first (concatenate middle (closes lib f))
  unfold ValueWrites Writes complete booleanBytes
  simp only [List.append_assoc]
  apply JsonWire.congr h
  intro w
  cases b <;>
    unfold write_value JsonNumbers.tagRun followedBy closeRun unit payload <;>
    simp only [JsonNumbers.format, lift, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;>
    rfl

end
end Feelite.JsonLeaves
