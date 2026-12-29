import JsonUnicode
import JsonPublic
import RenderSpelling

namespace Feelite.JsonLeaves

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
open RestatementView (stored IsNarrow WideReads)
open private read_domain from DecimalTextRenderingHost

noncomputable section

structure Library : Prop where
  ascii : JsonQuoted.Library
  unicode : JsonUnicode.Library
  view : ∀ {α : Type} (a : Arc α),
    alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global a = .ok a.val

abbrev Reply := core.result.Result Unit JsonError
abbrev Run := Result (Reply × Writer)

structure Fragment where
  data : List Nat
  reply : Reply

def complete (data : List Nat) : Fragment := ⟨data, .Ok ()⟩

def Writes (x : Fragment) (run : Writer → Run) : Prop :=
  ∀ w, (bytes w).length + x.data.length + 10 ≤ Usize.max →
    ∃ v, run w = .ok (x.reply, v) ∧ bytes v = bytes w ++ x.data

def ValueWrites (f : Format) (v : Value) (x : Fragment) :=
  Writes x (fun w => write_value w v f)

def introBytes (f : Format) (label : List Nat) := if tagged f then tag label else []
def closeBytes (f : Format) : List Nat := if tagged f then [93] else []

theorem beginTag (lib : Library) (f : Format) (w : Writer) (s : Str) (label : List Nat)
    (eq : JsonEscape.raw s = label) (safe : ∀ k ∈ label, JsonQuoted.literal k)
    (room : (bytes w).length + (introBytes f label).length ≤ Usize.max) :
    ∃ a, call (tagged f) (w, s, unit 44#u8) = .ok a ∧ bytes a = bytes w ++ introBytes f label := by
  cases f with
  | Standard =>
    refine ⟨w, ?_, ?_⟩
    · simp [call, tagged]
    · simp [introBytes, tagged]
  | Tagged =>
    obtain ⟨a, b, d, ha, hb, hd, out⟩ := JsonLabels.label lib.ascii w s label eq safe (by
      simp [introBytes, tag, tagged] at room
      omega)
    refine ⟨d, ?_, out⟩
    unfold unit at ha hd
    simp only [call, tagged, lift, Std.uncurry_apply_pair, Std.bind_ok, ↓reduceIte, ha, hb, hd, unit]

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
  intro w room
  cases f with
  | Standard =>
    apply JsonNumbers.standard w n out s run view
    simp only [complete, numeric, tagged, Bool.false_eq_true, ite_false, List.length_map] at room
    omega
  | Tagged =>
    simp only [complete, numeric, tagged, ↓reduceIte, List.length_append, List.length_map] at room
    obtain ⟨b, written, outBytes⟩ := JsonNumbers.wrapped lib.ascii w n out s run view (by
      simp [tag, JsonLabels.number] at room
      omega)
    refine ⟨b, written, ?_⟩
    simp only [complete, numeric, tagged, ↓reduceIte, outBytes, List.append_assoc]

theorem rejected (lib : Library) (text : PowerDiagnostics.Text) (f : Format)
    (n : feelite.number.Number) (d : feelite.number.render_segments.DigitDomain)
    (reads : IsNarrow n ∨ WideReads) (bad : (stored n).2 = .Err d) :
    ValueWrites f (.Number n) ⟨introBytes f JsonLabels.number, .Err (JsonNumbers.failure d)⟩ := by
  intro w room
  have domain := (read_domain n (fun wide => reads.resolve_left wide)).trans (congrArg Result.ok bad)
  exact JsonNumbers.rejected lib.ascii text w n d f domain (by omega)

def stringTag := [115, 116, 114, 105, 110, 103]

def stringBytes (f : Format) (x : String) :=
  introBytes f stringTag ++ quoted x.toList ++ closeBytes f

theorem string (lib : Library) (f : Format) (a : Arc Str) (x : String) (text : RenderText.Bytes a.val x) :
    ValueWrites f (.String a) (complete (stringBytes f x)) := by
  intro w room
  simp only [complete, stringBytes, List.length_append] at room
  obtain ⟨u, hu, eu⟩ := beginTag lib f w (toStr "string") stringTag (by unfold JsonEscape.raw; decide +kernel)
    (by simp [stringTag, JsonQuoted.literal]) (by omega)
  obtain ⟨v, hv, ev⟩ := JsonUnicode.quote lib.unicode u a.val x.toList (JsonUnicode.encoding _ _ text) (by
    rw [eu, List.length_append]; omega)
  unfold unit at hu
  cases f <;> simp only [tagged] at hu
  case Standard =>
    refine ⟨v, ?_, ?_⟩
    · unfold write_value
      simp only [complete, JsonNumbers.format, lift, hu, lib.view, hv, Std.bind_ok, tagged, Bool.false_eq_true, ite_false]
    · simp [complete, stringBytes, ev, eu, closeBytes, tagged]
  case Tagged =>
    obtain ⟨z, hz, ez⟩ := atom v 93#u8 (by rw [ev, eu, List.length_append, List.length_append]; omega)
    refine ⟨z, ?_, ?_⟩
    · unfold write_value
      unfold unit at hz
      simp only [complete, JsonNumbers.format, lift, hu, lib.view, hv, hz, Std.bind_ok, tagged, ↓reduceIte]
    · simp only [complete, stringBytes, ez, ev, eu, closeBytes, tagged, ↓reduceIte, List.append_assoc]
      rfl

def nullBytes (f : Format) : List Nat :=
  if tagged f then [91, 34, 110, 117, 108, 108, 34, 93] else [110, 117, 108, 108]

theorem null (lib : Library) (f : Format) :
    ValueWrites f .Null (complete (nullBytes f)) := by
  intro w room
  cases f with
  | Standard =>
    let s := Array.to_slice (Array.make 4#usize [110#u8,117#u8,108#u8,108#u8])
    obtain ⟨a, ha, eq⟩ := JsonUnicode.write w s [110,117,108,108] rfl (by
      simp [complete, nullBytes, tagged] at room
      simp; omega)
    refine ⟨a, ?_, eq⟩
    unfold write_value
    simp only [complete, JsonNumbers.format, tagged, Bool.false_eq_true, ite_false, lift, ha, Std.bind_ok, s]
  | Tagged =>
    change (bytes w).length + 8 + 10 ≤ Usize.max at room
    obtain ⟨a, ha, ea⟩ := atom w 91#u8 (by omega)
    have eq : JsonEscape.raw (toStr "null") = [110,117,108,108] := by unfold JsonEscape.raw; decide +kernel
    obtain ⟨b, hb, eb⟩ := JsonQuoted.quote lib.ascii a (toStr "null")
      (by change ∀ k ∈ JsonEscape.raw _, _; rw [eq]; simp [JsonQuoted.literal])
      (by rw [ea, List.length_append]
          have len := congrArg List.length eq
          simp only [JsonEscape.raw, List.length_map] at len
          simp only [List.length_cons, List.length_nil] at len ⊢
          omega)
    obtain ⟨z, hz, ez⟩ := atom b 93#u8 (by
      rw [eb, ea]
      unfold JsonEscape.raw at eq
      rw [eq]
      simp only [List.length_append, List.length_nil, List.length_cons]
      omega)
    refine ⟨z, ?_, ?_⟩
    · unfold write_value
      unfold unit at ha hz
      simp only [complete, JsonNumbers.format, tagged, call, lift, Std.bind_ok, Std.uncurry_apply_pair,
        ↓reduceIte, ha, hb, hz]
    · unfold JsonEscape.raw at eq
      rw [ez, eb, ea, eq]
      simp only [List.append_assoc]; rfl

def booleanTag := [98, 111, 111, 108, 101, 97, 110]

def word (b : Bool) : List Nat :=
  if b then [116,114,117,101] else [102,97,108,115,101]

def payload (b : Bool) : Slice U8 :=
  if b then Array.to_slice (Array.make 4#usize [116#u8,114#u8,117#u8,101#u8])
  else Array.to_slice (Array.make 5#usize [102#u8,97#u8,108#u8,115#u8,101#u8])

def booleanBytes (f : Format) (b : Bool) :=
  introBytes f booleanTag ++ word b ++ closeBytes f

theorem boolean (lib : Library) (f : Format) (b : Bool) :
    ValueWrites f (.Boolean b) (complete (booleanBytes f b)) := by
  intro w room
  simp only [complete, booleanBytes, List.length_append] at room
  obtain ⟨u, hu, eu⟩ := beginTag lib f w (toStr "boolean") booleanTag (by unfold JsonEscape.raw; decide +kernel)
    (by simp [booleanTag, JsonQuoted.literal]) (by omega)
  obtain ⟨v, hv, ev⟩ := JsonUnicode.write u (payload b) (word b) (by cases b <;> rfl)
    (by rw [eu, List.length_append]; omega)
  unfold unit at hu
  cases f <;> simp only [tagged] at hu
  case Standard =>
    refine ⟨v, ?_, ?_⟩
    · unfold write_value
      cases b <;> simp only [payload, complete, JsonNumbers.format, lift, hu, Std.bind_ok, tagged,
        Bool.false_eq_true, ite_false, ite_true] at hv ⊢ <;> rw [hv, Std.bind_ok]
    · simp [complete, booleanBytes, ev, eu, closeBytes, tagged]
  case Tagged =>
    obtain ⟨z, hz, ez⟩ := atom v 93#u8 (by rw [ev, eu, List.length_append, List.length_append]; omega)
    refine ⟨z, ?_, ?_⟩
    · unfold write_value
      unfold unit at hz
      cases b <;> simp only [payload, complete, JsonNumbers.format, lift, hu, Std.bind_ok, tagged,
        Bool.false_eq_true, ite_false, ite_true] at hv ⊢ <;> rw [hv, Std.bind_ok, hz, Std.bind_ok]
    · simp only [complete, booleanBytes, ez, ev, eu, closeBytes, tagged, ↓reduceIte, List.append_assoc]
      rfl

end
end Feelite.JsonLeaves
