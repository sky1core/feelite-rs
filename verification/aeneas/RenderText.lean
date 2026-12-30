import RenderCalls
import DecimalTextRenderingProof
import PowerDiagnostics
import RestatementView
import Batteries.Tactic.OpenPrivate

namespace Feelite.RenderText

open Aeneas Aeneas.Std
open RenderExtract
open RenderExtract.eval.conversion (StringRendering)
open feelite.number (Number)
open RestatementView
open feelite.diagnostic (Span Diagnostic)
open PublicClassificationSpecIndependent (Publishable signedValue)
open DecimalTextRenderingMath (plain_ascii plain_length plain_utf8 plain_utf8_size)
open DecimalTextRenderingSpec (Plain)
open private output_slice from DecimalTextRenderingHost
open private read_fields from DecimalTextRenderingHost
open private render_codes from DecimalTextRenderingProof
open private make from PowerDiagnostics

noncomputable section

def Bytes (s : Str) (t : String) : Prop :=
  s.val.map (fun b => b.val) = t.toUTF8.data.toList.map UInt8.toNat

structure Buffer : Prop where
  used : ∀ x : String, x.utf8ByteSize ≤ 65536 →
    ∃ n, alloc.string.String.len x = .ok n ∧ n.val = x.utf8ByteSize
  size : ∀ s : Str, ∃ n, core.str.Str.len s = .ok n ∧ n.val = s.val.length
  append : ∀ (x : String) (s : Str) (y : String), Bytes s y →
    x.utf8ByteSize + y.utf8ByteSize ≤ 65536 →
    alloc.string.String.push_str x s = .ok (x ++ y)

def limit (span : Span) : Diagnostic :=
  ⟨span, .Borrowed (toStr "RESOURCE_LIMIT"), toStr "string",
    toStr "string conversion bytes", none, toStr ""⟩

theorem capacity :
    ∃ k, limits.MAX_VALUE_STRING_BYTES = .ok k ∧ k.val = 65536 := by
  have bits : (10 : ℤ) < (System.Platform.numBits : ℤ) := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have spec := UScalar.ShiftLeft_IScalar_spec 64#usize 10#i32
    (UScalar.size .Usize) (by decide) bits rfl
  obtain ⟨k, shift, value, _⟩ := DivisionProof.checked spec
  change k.val = 65536 % UScalar.size .Usize at value
  refine ⟨k, by unfold limits.MAX_VALUE_STRING_BYTES; exact shift,
    value.trans (Nat.mod_eq_of_lt ?_)⟩
  rw [UScalar.size, UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

theorem fits (used added cap : Usize) :
    number.render_segments.fits_output used added cap =
      .ok (decide (used.val + added.val ≤ cap.val)) := by
  unfold number.render_segments.fits_output
  by_cases h : used ≤ cap
  · obtain ⟨k, sub, diff, _⟩ := DivisionProof.checked
      (Usize.sub_spec (x := cap) (y := used) h)
    rw [ite_eq_left h, sub, Std.bind_ok]
    have le : used.val ≤ cap.val := h
    simp only [UScalar.le_equiv]
    congr 2
    apply propext
    omega
  · rw [ite_eq_right h]
    have large : ¬used.val + added.val ≤ cap.val := by
      have : ¬used.val ≤ cap.val := h
      omega
    rw [decide_eq_false large]

theorem bytes (c : DecimalTextRenderingPremises.Contracts) (n : Number)
    (hp : Publishable (RestatementView.value (stored n).1)) (reads : IsNarrow n ∨ WideReads) :
    ∃ (codes : List Nat) (out : feelite.number.decimal_text.PlainDecimal) (s : Str),
      Plain (RestatementView.value (stored n).1) codes ∧
      Number.render_checked_digits n = .ok out ∧ out.as_bytes = .ok s ∧
      out.as_str = .ok s ∧ s.val.map (fun b => b.val) = codes ∧
      Bytes s (String.ofList (codes.map Char.ofNat)) ∧ s.val.length ≤ 41 := by
  have signed : signedValue (stored n).1 = RestatementView.value (stored n).1 := by
    have magnitude : ∀ words : List U64,
        PublicClassificationSpecIndependent.limbsValue words =
          words.foldr (fun word higher => word.val + 2 ^ 64 * higher) 0 := by
      intro words
      induction words with
      | nil => rfl
      | cons word tail ih => simp only [PublicClassificationSpecIndependent.limbsValue, List.foldr_cons, ih]
    simp only [signedValue, PublicClassificationSpecIndependent.exactValue, PublicClassificationSpecIndependent.valueOf,
      PublicClassificationSpecIndependent.coefficientValue, RestatementView.value,
      RestatementView.coefficientValue, magnitude, mul_assoc]
  obtain ⟨codes, plain, out, run, hw⟩ := render_codes c (stored n).1 (signed.symm ▸ hp)
  rw [signed] at plain
  have rendered : Number.render_checked_digits n = .ok out := by
    have fields := read_fields n (fun wide => reads.resolve_left wide)
    simp only [Number.render_checked_digits, fields, Std.bind_ok, run]
  obtain ⟨s, hs, taken⟩ := output_slice out hw.1
  have eq : s.val.map (fun b => b.val) = codes := taken ▸ hw.2
  have ascii : ∀ b ∈ s.val, b.val < 128 := by
    intro b hb
    apply plain_ascii plain
    rw [← eq]
    exact List.mem_map_of_mem hb
  refine ⟨codes, out, s, plain, rendered, hs, ?_, eq, eq.trans (plain_utf8 plain).symm, ?_⟩
  · simp only [feelite.number.decimal_text.PlainDecimal.as_str, hs, Std.bind_ok,
      c.utfHolds s ascii, core.result.Result.expect]
  · simpa only [← eq, List.length_map] using (plain_length hp plain).2

def outcome (r : StringRendering) (y : String) :=
  if r.text.utf8ByteSize + y.utf8ByteSize ≤ 65536
  then (core.result.Result.Ok (E := feelite.eval.failure.EvaluationFailure) (), {r with text := r.text ++ y})
  else (.Err (.Failure (limit r.span)), r)

theorem length {s : Str} {y : String} (h : Bytes s y) :
    s.val.length = y.utf8ByteSize := by
  simpa only [List.length_map, Array.length_toList, ByteArray.size_data, String.toUTF8_eq_toByteArray, String.size_toByteArray] using
    congrArg List.length h

def Checks.write : Prop :=
  Buffer → PowerDiagnostics.Text → ∀ (r : StringRendering) (s : Str) (y : String),
    Bytes s y → r.text.utf8ByteSize ≤ 65536 → r.write s = .ok (outcome r y)

theorem write : Checks.write := by
  intro lib text r s y hy small
  obtain ⟨a, used, xlen⟩ := lib.used r.text small
  obtain ⟨b, read, ylen⟩ := lib.size s
  obtain ⟨k, cap, exactCap⟩ := capacity
  unfold StringRendering.write
  simp only [used, read, cap, Std.bind_ok, fits, xlen, ylen, length hy, exactCap, outcome, decide_eq_true_eq]
  split
  · rename_i good
    simp only [lib.append _ _ _ hy good, Std.bind_ok]
  · have diag := make text r.span (toStr "RESOURCE_LIMIT") "string conversion bytes" (by rw [U32.max_eq]; decide)
    simp only [StringRendering.limited, diag, Std.bind_ok, feelite.diagnostic.Diagnostic.at_operation,
      core.convert.IntoFrom.into, text.2.1, limit]

def Checks.number : Prop :=
  Buffer → PowerDiagnostics.Text → DecimalTextRenderingPremises.Contracts →
  ∀ (r : StringRendering) (n : Number), r.text.utf8ByteSize ≤ 65536 →
    Publishable (RestatementView.value (stored n).1) → (IsNarrow n ∨ WideReads) →
    ∃ codes, Plain (RestatementView.value (stored n).1) codes ∧ codes.length ≤ 41 ∧
      r.advance (.Value (.Number n)) = .ok (outcome r (String.ofList (codes.map Char.ofNat)))

theorem number : Checks.number := by
  intro lib text c r n small hp reads
  obtain ⟨codes, out, s, plain, run, _, decoded, _, eq, _⟩ := bytes c n hp reads
  refine ⟨codes, plain, (plain_length hp plain).2, ?_⟩
  simp only [StringRendering.advance, run, Std.bind_ok, decoded]
  exact write lib text r s _ eq small

end
end Feelite.RenderText

#print axioms Feelite.RenderText.write
#print axioms Feelite.RenderText.number
