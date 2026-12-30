import JsonWriter
import DecimalTextRenderingProof
import Batteries.Tactic.OpenPrivate

namespace Feelite.JsonNumbers

open Aeneas Aeneas.Std
open RenderExtract
open JsonExtract
open JsonExtract.json_wire (Writer Format WireError)
open JsonExtract.json_interchange (write_value JsonError)
open JsonExtract.json_interchange.write_value.closure.Insts.CoreOpsFunctionFnTupleMut4WriterShared2StrShared5SliceU8Tuple (call)
open JsonWire (bytes unit atom)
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

theorem standard (w : Writer) (n : Number) (out : PlainDecimal) (s : Slice U8)
    (run : render_number n = .ok (.Ok out)) (view : out.as_bytes = .ok s)
    (room : (bytes w).length + s.val.length ≤ Usize.max) :
    ∃ v, write_value w (.Number n) .Standard = .ok (.Ok (), v) ∧
      bytes v = bytes w ++ s.val.map (fun b => b.val) := by
  obtain ⟨v, written, eq⟩ := JsonWire.put w s room
  refine ⟨v, ?_, eq⟩
  unfold write_value
  simp only [format, tagged, call, lift, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ite_false,
    run, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, view, written]

theorem wrapped (lib : JsonQuoted.Library) (w : Writer) (n : Number) (out : PlainDecimal)
    (s : Slice U8) (run : render_number n = .ok (.Ok out)) (view : out.as_bytes = .ok s)
    (room : (bytes w).length + s.val.length + 13 ≤ Usize.max) :
    ∃ v, write_value w (.Number n) .Tagged = .ok (.Ok (), v) ∧
      bytes v = bytes w ++ tag number ++ [34] ++ s.val.map (fun b => b.val) ++ [34, 93] := by
  obtain ⟨a, ha, ea⟩ := JsonLabels.beginNumber lib w (by omega)
  obtain ⟨b, hb, eb⟩ := JsonWire.decimal a out s view (by
    rw [ea, List.length_append]; change (bytes w).length + 10 + s.val.length + 2 ≤ Usize.max; omega)
  obtain ⟨v, hv, ev⟩ := atom b 93#u8 (by
    rw [eb, ea]; simp only [List.length_append, List.length_map]
    change (bytes w).length + 10 + 1 + s.val.length + 1 + 1 ≤ Usize.max; omega)
  refine ⟨v, ?_, ?_⟩
  · unfold write_value
    unfold unit at ha hv
    simp only [format, tagged, lift, ha, Std.bind_ok, ↓reduceIte, run, core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch, hb, hv]
  · rw [ev, eb, ea]; simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl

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

theorem rejected (lib : JsonQuoted.Library) (text : PowerDiagnostics.Text)
    (w : Writer) (n : Number) (d : DigitDomain) (f : Format)
    (bad : n.public_domain = .ok (.Err d)) (room : (bytes w).length + 10 ≤ Usize.max) :
    ∃ v, write_value w (.Number n) f = .ok (.Err (failure d), v) ∧
      bytes v = bytes w ++ (if tagged f then tag number else []) := by
  obtain ⟨v, hv, ev⟩ := JsonLabels.beginNumber lib w room
  unfold unit at hv
  cases f
  case' Standard =>
    refine ⟨w, ?_, by simp [tagged]⟩
    unfold write_value
    simp only [format, tagged, lift, call, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ite_false]
  case' Tagged =>
    refine ⟨v, ?_, ev⟩
    unfold write_value
    simp only [format, tagged, lift, hv, Std.bind_ok]
  all_goals
    simp only [invalid n d bad, core.result.Result.map_err, Std.bind_ok, bind_tc_ok,
      P.Insts.CoreOpsFunctionFnOnceTupleDigitDomainWireError.call_once, WireError.NumberFormat.constructor,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      diagnostic text]

end
end Feelite.JsonNumbers
