import JsonNumbers
import DecimalConversion
import RestatementView

namespace Feelite.JsonPublic

open Aeneas Aeneas.Std
open RenderExtract
open JsonExtract
open JsonExtract.json_wire (Writer Format VERSION)
open JsonExtract.json_interchange (encode write_value JsonError)
open JsonExtract.json_interchange.Value (to_json to_tagged_json)
open JsonWire (bytes atom)
open JsonLabels (tag version number)
open JsonNumbers (tagged failure)
open feelite.number (Number)
open feelite.number.render_segments (DigitDomain)
open PublicClassificationSpecIndependent (signedValue Publishable Allowed)
open DecimalTextRenderingSpec (Plain)
open RestatementView (stored IsNarrow WideReads)
open private read_domain from DecimalTextRenderingHost

noncomputable section

def empty : Writer := ⟨alloc.vec.Vec.new U8⟩

theorem empty_bytes : bytes empty = [] := by rfl

def ErrorTotal : Prop := ∀ result : core.result.Result Unit DigitDomain,
  ∃ e, core.result.Result.err result = .ok e

private theorem capacity : JsonExtract.limits.MAX_VALUE_BYTES = .ok 1048576#usize := by
  have bits : (20 : ℤ) < (System.Platform.numBits : ℤ) := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  obtain ⟨k, run, v, _⟩ := DivisionProof.checked
    (UScalar.ShiftLeft_IScalar_spec 1#usize 20#i32 (UScalar.size .Usize) (by decide) bits rfl)
  have size : 1048576 < UScalar.size .Usize := by
    rw [UScalar.size, UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  change k.val = 1048576 % UScalar.size .Usize at v
  rw [Nat.mod_eq_of_lt size] at v
  rw [JsonExtract.limits.MAX_VALUE_BYTES, run, UScalar.eq_of_val_eq (j := 1048576#usize) v]

theorem admitNumber (get : ErrorTotal) (n : Number) (reads : IsNarrow n ∨ WideReads) :
    ∃ v, value.Value.layout (.Number n) = .ok v ∧ v.contains_function = false ∧
      JsonExtract.value.ValueLayout.check_size v = .ok (.Ok ()) := by
  obtain ⟨e, err⟩ := get (stored n).2
  obtain ⟨strings, cap, _⟩ := RenderText.capacity
  simp only [value.Value.layout, read_domain n (fun wide => reads.resolve_left wide),
    err, Std.bind_ok, value.LayoutUse.scalar,
    value.ValueLayout.scalar]
  refine ⟨_, rfl, rfl, ?_⟩
  simp only [JsonExtract.value.ValueLayout.check_size, JsonExtract.limits.MAX_VALUE_DEPTH,
    JsonExtract.limits.MAX_VALUE_ITEMS, RenderExtract.number.LOGICAL_NUMBER_BYTES, cap, capacity, Std.bind_ok]
  split_ifs <;> first | rfl | scalar_tac

theorem raw (get : ErrorTotal) (n : Number) (reads : IsNarrow n ∨ WideReads) (w : Writer)
    (run : write_value empty (.Number n) .Standard = .ok (.Ok (), w)) :
    to_json (.Number n) = .ok (.Ok w.output) := by
  obtain ⟨l, layout, valid, size⟩ := admitNumber get n reads
  have start : Writer.new = .ok empty := by rfl
  simp only [to_json, encode, layout, valid, Bool.false_eq_true, ite_false, size, Std.bind_ok,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, start, JsonNumbers.format,
    tagged, run, Std.uncurry_apply_pair, Writer.finish]

def wire (codes : List Nat) :=
  tag version ++ tag number ++ [34] ++ codes ++ [34, 93, 93]

theorem encoded (lib : JsonQuoted.Library) (get : ErrorTotal)
    (n : Number) (reads : IsNarrow n ∨ WideReads)
    (out : feelite.number.decimal_text.PlainDecimal) (s : Slice U8)
    (run : feelite.number.decimal_text.render_number n = .ok (.Ok out))
    (view : out.as_bytes = .ok s) (small : s.val.length ≤ 41) :
    ∃ v : alloc.vec.Vec U8, to_tagged_json (.Number n) = .ok (.Ok v) ∧
      v.val.map (fun b => b.val) = wire (s.val.map (fun b => b.val)) := by
  obtain ⟨l, layout, valid, size⟩ := admitNumber get n reads
  obtain ⟨a, b, c, ha, hb, hc, ec⟩ := JsonLabels.envelope lib empty empty_bytes
  obtain ⟨w, hw, ew⟩ := JsonNumbers.wrapped lib c n out s run view (by
    rw [ec]; change 14 + s.val.length + 13 ≤ Usize.max; scalar_tac)
  obtain ⟨z, hz, ez⟩ := atom w 93#u8 (by
    rw [ew, ec]; simp only [List.length_append, List.length_map]
    change 14 + 10 + 1 + s.val.length + 2 + 1 ≤ Usize.max; scalar_tac)
  refine ⟨z.output, ?_, ?_⟩
  · have start : Writer.new = .ok empty := by rfl
    unfold JsonWire.unit at ha hc hz
    simp only [to_tagged_json, encode, layout, valid, Bool.false_eq_true, ↓reduceIte, size, Std.bind_ok,
      core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, start, JsonNumbers.format,
      tagged, lift, ha, hb, hc, hw, Std.uncurry_apply_pair, hz, Writer.finish]
  · change bytes z = _
    rw [ez, ew, ec]
    simp only [wire, List.append_assoc, List.cons_append, List.nil_append]
    rfl

theorem rejected (lib : JsonQuoted.Library) (get : ErrorTotal) (text : PowerDiagnostics.Text)
    (n : Number) (reads : IsNarrow n ∨ WideReads) (d : DigitDomain) (bad : (stored n).2 = .Err d) :
    to_json (.Number n) = .ok (.Err (failure d)) ∧
    to_tagged_json (.Number n) = .ok (.Err (failure d)) := by
  obtain ⟨l, layout, valid, size⟩ := admitNumber get n reads
  have domain : n.public_domain = .ok (.Err d) :=
    (read_domain n (fun wide => reads.resolve_left wide)).trans (congrArg Result.ok bad)
  obtain ⟨a, b, c, ha, hb, hc, ec⟩ := JsonLabels.envelope lib empty empty_bytes
  obtain ⟨w, plain, _⟩ := JsonNumbers.rejected lib text empty n d .Standard domain (by
    rw [empty_bytes, List.length_nil]; scalar_tac)
  obtain ⟨v, wrapped, _⟩ := JsonNumbers.rejected lib text c n d .Tagged domain (by
    rw [ec]; change 14 + 10 ≤ Usize.max; scalar_tac)
  have start : Writer.new = .ok empty := by rfl
  unfold JsonWire.unit at ha hc
  simp only [to_json, to_tagged_json, encode, layout, valid, Bool.false_eq_true, ↓reduceIte, size,
    Std.bind_ok, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, start,
    JsonNumbers.format, tagged, lift, ha, hb, hc, plain, wrapped, Std.uncurry_apply_pair,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  constructor <;>
    exact Std.bind_ok (failure d) (fun e => .ok (core.result.Result.Err (T := alloc.vec.Vec U8) e))

def Checks.encodeNumber : Prop :=
  JsonQuoted.Library → ErrorTotal → PowerDiagnostics.Text → DecimalConversion.Calls →
  ∀ n : Number, Allowed (signedValue (stored n).1) (stored n).2 →
    let standard := to_json (.Number n)
    let wrapped := to_tagged_json (.Number n)
    (IsNarrow n ∨ WideReads) →
    (Publishable (signedValue (stored n).1) →
      ∃ (codes : List Nat) (v w : alloc.vec.Vec U8), Plain (signedValue (stored n).1) codes ∧
        standard = .ok (.Ok v) ∧ v.val.map (fun b => b.val) = codes ∧
        wrapped = .ok (.Ok w) ∧ w.val.map (fun b => b.val) = wire codes) ∧
    (¬ Publishable (signedValue (stored n).1) →
      ∃ d, (stored n).2 = .Err d ∧ standard = .ok (.Err (failure d)) ∧
        wrapped = .ok (.Err (failure d)))

theorem encodeNumber : Checks.encodeNumber := by
  intro lib get text c n cache
  dsimp only
  intro reads
  constructor
  · intro fits
    obtain ⟨codes, out, s, plain, digits, view, eq, small⟩ :=
      JsonNumbers.public_bytes c.contracts n reads fits
    have ok := PublicClassificationSpecIndependent.allowed_publishable _ _ fits cache
    have domain := (read_domain n (fun wide => reads.resolve_left wide)).trans (congrArg Result.ok ok)
    have run := JsonNumbers.rendered n out domain digits
    obtain ⟨w, hw, ew⟩ := JsonNumbers.standard empty n out s run view (by
      rw [empty_bytes, List.length_nil]; scalar_tac)
    obtain ⟨v, hv, ev⟩ := encoded lib get n reads out s run view small
    refine ⟨codes, w.output, v, plain, raw get n reads w hw, ?_, hv, ?_⟩
    · change bytes w = _
      rw [ew, empty_bytes, List.nil_append]; exact eq
    · rw [ev]; exact congrArg wire eq
  intro bad
  cases h : (stored n).2 with
  | Ok u =>
    cases u
    rw [h] at cache
    exact (bad cache).elim
  | Err d => exact ⟨d, rfl, rejected lib get text n reads d h⟩

end
end Feelite.JsonPublic

#print axioms Feelite.JsonPublic.encodeNumber
