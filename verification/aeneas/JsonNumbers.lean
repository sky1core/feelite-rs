import JsonWriter
import DecimalTextRenderingProof
import Batteries.Tactic.OpenPrivate

namespace Feelite.JsonNumbers

open Aeneas Aeneas.Std
open RenderExtract
open JsonExtract
open JsonExtract.json_wire (Writer Format WireError)
open JsonExtract.json_interchange (write_value JsonError)
open JsonExtract.json_interchange.write_value.closure.Insts.CoreOpsFunctionFnTupleMut4WriterShared2StrShared5SliceU8ResultTupleWireError (call)
open JsonWire (Buffer Executes Writes returned followedBy unit atom concatenate)
open JsonLabels (tag number)
open feelite.number (Number)
open feelite.number.render_segments (DigitDomain)
open feelite.number.decimal_text (PlainDecimal render_number)
open RestatementView (stored IsNarrow WideReads)
open PublicClassificationSpecIndependent (signedValue Publishable)
open DecimalTextRenderingSpec (Plain)
open private make from PowerDiagnostics
open private read_fields output_slice from DecimalTextRenderingHost
open private render_codes from DecimalTextRenderingProof

noncomputable section

def tagged : Format → Bool
  | .Standard => false
  | .Tagged => true

theorem format (f : Format) :
    json_wire.Format.Insts.CoreCmpPartialEqFormat.eq f .Tagged = .ok (tagged f) := by
  cases f <;> simp [json_wire.Format.Insts.CoreCmpPartialEqFormat.eq,
    Format.read_discriminant, tagged]

theorem rendered (n : Number) (out : PlainDecimal) (h : n.public_domain = .ok (.Ok ()))
    (run : n.render_checked_digits = .ok out) : render_number n = .ok (.Ok out) := by
  simp only [render_number, h, run, Std.bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]

theorem invalid (n : Number) (d : DigitDomain) (h : n.public_domain = .ok (.Err d)) :
    render_number n = .ok (.Err d) := by
  simp only [render_number, h, Std.bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]
  exact Std.bind_ok d (fun v => .ok (core.result.Result.Err (T := PlainDecimal) v))

theorem public_bytes (c : DecimalTextRenderingPremises.Contracts) (n : Number) (reads : IsNarrow n ∨ WideReads)
    (fits : Publishable (signedValue (stored n).1)) :
    ∃ (codes : List Nat) (out : PlainDecimal) (s : Slice U8),
      Plain (signedValue (stored n).1) codes ∧ n.render_checked_digits = .ok out ∧
      out.as_bytes = .ok s ∧ s.val.map (fun b => b.val) = codes ∧ s.val.length ≤ 41 := by
  obtain ⟨codes, plain, out, digitRun, digitBytes⟩ := render_codes c (stored n).1 fits
  obtain ⟨s, view, taken⟩ := output_slice out digitBytes.1
  have eq : s.val.map (fun b => b.val) = codes := taken ▸ digitBytes.2
  have small : s.val.length ≤ 41 := by
    simpa only [← eq, List.length_map] using (DecimalTextRenderingMath.plain_length fits plain).2
  have digits : n.render_checked_digits = .ok out := by
    simp only [Number.render_checked_digits, read_fields n (fun wide => reads.resolve_left wide),
      Std.bind_ok, digitRun]
  exact ⟨codes, out, s, plain, digits, view, eq, small⟩

def tagBytes (f : Format) (label : List Nat) := if tagged f then tag label else []
def closeBytes (f : Format) : List Nat := if tagged f then [93] else []

def tagRun (f : Format) (s : Str) (w : Writer) :=
  call (tagged f) (w, s, unit 44#u8)

theorem beginTag (lib : JsonQuoted.Library) (buffer : Buffer) (f : Format) (s : Str)
    (codes : List Nat) (eq : s.val.map (fun b => b.val) = codes)
    (safe : ∀ k ∈ codes, JsonQuoted.literal k) : Writes (tagBytes f codes) (tagRun f s) := by
  cases f with
  | Standard => exact JsonWire.returns (.Ok ())
  | Tagged =>
    have final : Writes [44] (followedBy (·.put (unit 44#u8)) (returned (.Ok ()))) :=
      JsonWire.congr (atom buffer 44#u8) (fun w => (JsonWire.followedBy_return (·.put (unit 44#u8)) w).symm)
    have run := concatenate (atom buffer 91#u8)
      (concatenate (JsonQuoted.quote lib buffer s (eq.symm ▸ safe)) final)
    simp only [eq, List.append_assoc] at run
    change Writes (tag codes) _ at run
    apply JsonWire.congr run
    intro w
    unfold tagRun call followedBy unit returned
    simp only [tagged, lift, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
    rfl

theorem standard (buffer : Buffer) (n : Number) (out : PlainDecimal) (s : Slice U8)
    (run : render_number n = .ok (.Ok out)) (view : out.as_bytes = .ok s) :
    Writes (s.val.map (fun b => b.val)) (fun w => write_value w (.Number n) .Standard) := by
  apply JsonWire.congr (JsonWire.put buffer s)
  intro w
  unfold write_value
  simp only [format, tagged, call, lift, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ite_false,
    run, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, view]
  refine (JsonWire.followedBy_return (·.put s) w).symm.trans ?_
  rfl

theorem beginNumber (lib : JsonQuoted.Library) (buffer : Buffer) (f : Format) :
    Writes (tagBytes f number) (tagRun f (toStr "number")) :=
  beginTag lib buffer f _ _ (by decide +kernel) (by simp [number, JsonQuoted.literal])

theorem wrapped (lib : JsonQuoted.Library) (buffer : Buffer) (n : Number) (out : PlainDecimal)
    (s : Slice U8) (run : render_number n = .ok (.Ok out)) (view : out.as_bytes = .ok s) :
    Writes (tag number ++ [34] ++ s.val.map (fun b => b.val) ++ [34, 93])
      (fun w => write_value w (.Number n) .Tagged) := by
  have final : Writes [93] (followedBy (·.put (unit 93#u8)) (returned (.Ok ()))) :=
    JsonWire.congr (atom buffer 93#u8) (fun w => (JsonWire.followedBy_return (·.put (unit 93#u8)) w).symm)
  have h := concatenate (beginNumber lib buffer .Tagged)
    (concatenate (JsonWire.decimal buffer out s view) final)
  simp only [tagBytes, tagged, ↓reduceIte, List.append_assoc] at h
  change Writes (tag number ++ [34] ++ s.val.map (fun b => b.val) ++ [34, 93]) _ at h
  apply JsonWire.congr h
  intro w
  unfold write_value tagRun followedBy unit returned
  simp only [format, tagged, lift, Std.bind_ok, ↓reduceIte, run, core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch]
  rfl

def message : DigitDomain → Str
  | .Overflow => toStr "the numeric value is outside the supported range"
  | .FractionalPrecision => toStr "numeric value exceeds supported fractional precision"
  | .Precision => toStr "numeric value exceeds supported significant precision"

def failure (d : DigitDomain) : JsonError :=
  .InvalidNumber ⟨⟨0#usize, 0#usize, 1#usize, 1#usize⟩, .Borrowed (toStr "NUMBER_OVERFLOW"),
    toStr "", message d, none, toStr "DMN-1.6/numeric-semantics"⟩

theorem diagnostic (text : PowerDiagnostics.Text) (d : DigitDomain) :
    JsonError.Insts.CoreConvertFromWireError.from (.NumberFormat d) = .ok (failure d) := by
  cases d <;>
    simp only [JsonError.Insts.CoreConvertFromWireError.from, RenderExtract.number.DigitDomain.diagnostic_fields,
      feelite.number.NUMERIC_RANGE_MESSAGE, Std.bind_ok, Std.uncurry_apply_pair, make text,
      core.convert.IntoFrom.into, text.2.1, feelite.diagnostic.Diagnostic.with_cause, JsonExtract.number.literal.DECIMAL_CAUSE,
      message, failure]

theorem rejected (lib : JsonQuoted.Library) (buffer : Buffer)
    (n : Number) (d : DigitDomain) (f : Format) (bad : n.public_domain = .ok (.Err d)) :
    Executes (tagBytes f number) (.Err (.NumberFormat d)) (fun w => write_value w (.Number n) f) := by
  have h := concatenate (beginNumber lib buffer f) (JsonWire.returns (.Err (.NumberFormat d)))
  simp only [List.append_nil] at h
  apply JsonWire.congr h
  intro w
  unfold write_value tagRun followedBy unit returned
  simp only [format, invalid n d bad, lift, core.result.Result.map_err, Std.bind_ok, bind_tc_ok,
    P.Insts.CoreOpsFunctionFnOnceTupleDigitDomainWireError.call_once, WireError.NumberFormat.constructor,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  rfl

end
end Feelite.JsonNumbers
