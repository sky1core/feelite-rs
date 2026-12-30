import DecimalTextRenderingSpec

namespace Feelite.DecimalTextRenderingHost

open Aeneas Aeneas.Std RestatementView
open feelite.number

def HasCodes (out : decimal_text.PlainDecimal) (codes : List Nat) : Prop :=
  out.len.val ≤ 78 ∧ (out.bytes.val.take out.len.val).map (fun b => b.val) = codes

abbrev Utf8Fn (E : Type) := Slice U8 → Result (core.result.Result Str E)
abbrev OwnedFn := Str → Result String

def Utf8Premise {E : Type} (f : Utf8Fn E) : Prop :=
  ∀ (s : Slice U8), (∀ b ∈ s.val, b.val < 128) → f s = .ok (.Ok s)

def OwnedPremise (f : OwnedFn) : Prop :=
  ∀ (s : Str), (∀ b ∈ Slice.val s, b.val < 128) →
    f s = .ok (String.ofList ((Slice.val s).map (fun b => Char.ofNat b.val)))

private theorem read_domain (n : Number) (h : ¬ IsNarrow n → WideReads) :
    Number.public_domain n = .ok (stored n).2 := by
  cases n with
  | Narrow n =>
    obtain ⟨flags, _, _⟩ := n
    cases flags <;> rfl
  | Wide p =>
    unfold Number.public_domain
    change Std.bind (deref p) _ = _
    rw [h (fun impossible => impossible) p, Std.bind_ok]
    rfl

private theorem words2 {words : List U64} (size : words.length = 2) :
    ∃ lo hi, words = [lo, hi] := by
  match words with
  | lo :: hi :: tail =>
    have : tail.length = 0 := by simp only [List.length_cons] at size; omega
    rw [List.length_eq_zero_iff.mp this]
    exact ⟨lo, hi, rfl⟩
  | [] | [_] => simp at size

private theorem read_fields (n : Number) (h : ¬ IsNarrow n → WideReads) :
    Number.exact_operand n = .ok (stored n).1 := by
  cases n with
  | Narrow n =>
    obtain ⟨flags, e, coeff⟩ := n
    obtain ⟨lo, hi, hwords⟩ := words2 coeff.property
    have index (i : Usize) (within : i.val < 2) :
        Array.index_usize coeff i = .ok ([lo, hi][i.val]'(by simpa using within)) := by
      unfold Array.index_usize
      rw [Array.getElem?_Usize_eq, hwords, List.getElem?_eq_getElem]
    cases flags <;>
      simp only [Number.exact_operand, NarrowNumber.exact_operand, NarrowFlags.negative,
        index 0#usize (by decide), index 1#usize (by decide), Std.lift, Std.bind_ok,
        stored, narrowFields, hwords, narrowNegative]
    all_goals rfl
  | Wide p =>
    unfold Number.exact_operand
    change Std.bind (deref p) _ = _
    rw [h (fun impossible => impossible) p, Std.bind_ok]
    rfl

theorem public_failure (n : Number) (e : render_segments.DigitDomain)
    (reads : ¬ IsNarrow n → WideReads) (h : (stored n).2 = .Err e) :
    Number.to_decimal_text n = .ok (.Err e) := by
  have hrender : decimal_text.render_number n = .ok (.Err e) := by
    simp only [decimal_text.render_number, read_domain n reads, h, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact bind_ok e (fun v => .ok (core.result.Result.Err (T := decimal_text.PlainDecimal) v))
  simp only [Number.to_decimal_text, hrender, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  exact bind_ok e (fun v => .ok (core.result.Result.Err (T := String) v))

private theorem output_slice (out : decimal_text.PlainDecimal) (hlen : out.len.val ≤ 78) :
    ∃ s : Slice U8, out.as_bytes = .ok s ∧ s.val = out.bytes.val.take out.len.val := by
  have hsize : out.bytes.val.length = 78 := out.bytes.property
  have hindex : out.len ≤ out.bytes.to_slice.length := by
    change out.len.val ≤ out.bytes.to_slice.val.length
    simpa only [Array.to_slice, Slice.from_val, hsize] using hlen
  simp only [decimal_text.PlainDecimal.as_bytes, Array.index_SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.index, ite_eq_left hindex]
  exact ⟨_, rfl, by simp only [Slice.from_val, Array.to_slice, List.slice_zero_j]⟩

theorem public_success (hutf : Utf8Premise feelite.core.str.converts.from_utf8)
    (hown : OwnedPremise feelite.Str.Insts.AllocBorrowToOwnedString.to_owned)
    (n : Number) (out : decimal_text.PlainDecimal) (codes : List Nat)
    (reads : ¬ IsNarrow n → WideReads) (h : (stored n).2 = .Ok ())
    (hr : decimal_text.render_public (stored n).1 = .ok out)
    (hw : HasCodes out codes) (ha : ∀ c ∈ codes, c < 128) :
    Number.to_decimal_text n = .ok (.Ok (String.ofList (codes.map Char.ofNat))) := by
  obtain ⟨s, hs, hbytes⟩ := output_slice out hw.1
  have hcodes : s.val.map (fun b => b.val) = codes := hbytes ▸ hw.2
  have hascii : ∀ b ∈ s.val, b.val < 128 := by
    intro b hb
    apply ha
    rw [← hcodes]
    exact List.mem_map_of_mem hb
  have hstr : out.as_str = Result.ok (α := Str) s := by
    simp only [decimal_text.PlainDecimal.as_str, hs, bind_ok, hutf s hascii,
      core.result.Result.expect]
  have howned : feelite.Str.Insts.AllocBorrowToOwnedString.to_owned s =
      .ok (String.ofList (codes.map Char.ofNat)) := by
    rw [hown s hascii, ← hcodes, List.map_map]
    rfl
  simp only [Number.to_decimal_text, decimal_text.render_number, read_domain n reads,
    h, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, Number.render_checked_digits,
    read_fields n reads, hr, hstr]
  let finish (text : String) : Result (core.result.Result String render_segments.DigitDomain) :=
    .ok (.Ok text)
  refine (bind_ok (α := Str) s (fun str =>
    Aeneas.Std.bind (feelite.Str.Insts.AllocBorrowToOwnedString.to_owned str) finish)).trans ?_
  exact (congrArg (fun r => Aeneas.Std.bind r finish) howned).trans (bind_ok _ finish)

end Feelite.DecimalTextRenderingHost
