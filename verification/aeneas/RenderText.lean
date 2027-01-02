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

def byteCeiling : Nat := Isize.max.toNat

theorem byteCeiling_le : byteCeiling ≤ Usize.max ∧ 2 * byteCeiling ≤ Usize.max := by
  rcases System.Platform.numBits_eq with h | h <;>
    norm_num [byteCeiling, Isize.max, Isize.numBits, Usize.max, Usize.numBits, h]

theorem ceiling_cast : (IScalar.hcast .Usize core.num.Isize.MAX).val = byteCeiling := by
  have val : core.num.Isize.MAX.val = Isize.max := Isize.ofInt_val_eq _
  rw [IScalar.hcast_val_eq, val]
  rcases System.Platform.numBits_eq with h | h <;>
    norm_num [byteCeiling, Isize.max, Isize.numBits, UScalarTy.Usize_numBits_eq, h]

structure Buffer : Prop where
  used : ∀ x : String, x.utf8ByteSize ≤ Usize.max →
    ∃ n, alloc.string.String.len x = .ok n ∧ n.val = x.utf8ByteSize
  size : ∀ s : Str, ∃ n, core.str.Str.len s = .ok n ∧ n.val = s.val.length
  append : ∀ (x : String) (s : Str) (y out : String), Bytes s y →
    alloc.string.String.push_str x s = .ok out → out = x ++ y
  capacity : ∀ x : String, x.utf8ByteSize ≤ byteCeiling →
    ∃ c, alloc.string.String.capacity x = .ok c ∧ x.utf8ByteSize ≤ c.val
  reserve : ∀ (x : String) (extra : Usize), x.utf8ByteSize + extra.val ≤ byteCeiling →
    alloc.string.String.reserve_exact x extra = .ok x

def limit (span : Span) : Diagnostic :=
  ⟨span, .Borrowed (toStr "RESOURCE_LIMIT"), toStr "string",
    toStr "evaluation memory limit exceeded", none, toStr ""⟩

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

def capacity (r : StringRendering) : Nat := min r.max_bytes.val byteCeiling

theorem capacity_le (r : StringRendering) : capacity r ≤ r.max_bytes.val := min_le_left _ _

theorem reserve_append (lib : Buffer) (x : String) (additional : Usize)
    (fits : x.utf8ByteSize + additional.val ≤ byteCeiling) :
    eval.reserve_string_append x additional = .ok x := by
  let limit := IScalar.hcast .Usize core.num.Isize.MAX
  have ceiling : limit.val = byteCeiling := ceiling_cast
  obtain ⟨c, capacity, accommodates⟩ := lib.capacity x (by omega)
  obtain ⟨half, divide, _⟩ := DivisionProof.checked
    (Usize.div_spec (x := limit) (y := 2#usize) (by decide +kernel))
  unfold eval.reserve_string_append
  simp only [limit] at divide
  simp only [capacity, lift, Std.bind_ok, divide]
  by_cases large : c > half
  · rw [ite_eq_left large]
    obtain ⟨n, read, len⟩ := lib.used x (by have h := byteCeiling_le.1; omega)
    obtain ⟨free, sub, _, _⟩ := DivisionProof.checked
      (Usize.sub_spec (x := c) (y := n) (by omega))
    rw [read, Std.bind_ok, sub, Std.bind_ok]
    by_cases grow : additional > free
    · obtain ⟨extra, run, size, _⟩ := DivisionProof.checked
        (Usize.sub_spec (x := limit) (y := n) (by omega))
      simp only [limit] at run
      simp only [ite_eq_left grow, Std.bind_ok, run]
      exact lib.reserve x extra (by omega)
    · exact ite_eq_right grow
  · exact ite_eq_right large

def outcome (r : StringRendering) (y : String) :=
  if r.text.utf8ByteSize + y.utf8ByteSize ≤ capacity r
  then (core.result.Result.Ok (E := feelite.eval.failure.EvaluationFailure) (), {r with text := r.text ++ y})
  else (.Err (.Failure (limit r.span)), r)

theorem length {s : Str} {y : String} (h : Bytes s y) :
    s.val.length = y.utf8ByteSize := by
  simpa only [List.length_map, Array.length_toList, ByteArray.size_data, String.toUTF8_eq_toByteArray, String.size_toByteArray] using
    congrArg List.length h

theorem bytes_unique {s t : Str} {y : String} (hs : Bytes s y) (ht : Bytes t y) : s = t := by
  apply Slice.ext
  exact List.map_injective_iff.mpr (fun _ _ => UScalar.eq_of_val_eq) (hs.trans ht.symm)

def AppendReturns (x : String) (s : Str) : Prop :=
  ∃ out, alloc.string.String.push_str x s = .ok out

def AppendsReturn : List (String × Str) → Prop
  | [] => True
  | (x, s) :: rest => AppendReturns x s ∧ AppendsReturn rest

@[simp] theorem appendsReturn_append (xs ys : List (String × Str)) :
    AppendsReturn (xs ++ ys) ↔ AppendsReturn xs ∧ AppendsReturn ys := by
  induction xs with
  | nil => simp [AppendsReturn]
  | cons call rest ih => cases call; simp [AppendsReturn, ih, and_assoc]

def appendCalls (s : Str) (y x : String) (cap : Nat) : List (String × Str) :=
  if x.utf8ByteSize + y.utf8ByteSize ≤ cap then [(x, s)] else []

abbrev writeCalls (r : StringRendering) (s : Str) (y : String) : List (String × Str) :=
  appendCalls s y r.text (capacity r)

def Continues (returns : Prop) (run next : Result α) : Prop :=
  ∀ out, run = .ok out ↔ returns ∧ next = .ok out

theorem Continues.bind {α β : Type} {returns : Prop} {run : Result α} {a : α} {f : α → Result β} {out : β}
    (h : Continues returns run (.ok a)) :
    Std.bind run f = .ok out ↔ returns ∧ f a = .ok out := by
  constructor
  · intro ran
    obtain ⟨v, first, last⟩ := NumberStorageProof.bind_returned ran
    obtain ⟨ready, eq⟩ := (h v).mp first
    cases Result.ok_injective eq
    exact ⟨ready, last⟩
  · rintro ⟨ready, last⟩
    rw [(h a).mpr ⟨ready, rfl⟩, Std.bind_ok, last]

theorem Continues.trans {xs ys : List (String × Str)} {run next tail : Result α}
    (h : Continues (AppendsReturn xs) run next) (k : Continues (AppendsReturn ys) next tail) :
    Continues (AppendsReturn (xs ++ ys)) run tail := by
  intro out
  rw [h out, k out, appendsReturn_append, and_assoc]

theorem Continues.run {ready returns : Prop} {m next : Result α} {post : α → Prop}
    (h : Continues ready m next) (k : Run returns next post) :
    Run (ready ∧ returns) m post := by
  exact ⟨fun v hv => k.1 v ((h v).mp hv).2, fun ⟨hr, hret⟩ => by
    obtain ⟨v, hv⟩ := k.2 hret
    exact ⟨v, (h v).mpr ⟨hr, hv⟩⟩⟩

theorem Continues.no_appends {m next : Result α} (h : Continues (AppendsReturn []) m next)
    {out : α} (returned : next = .ok out) : m = .ok out :=
  (h out).mpr ⟨trivial, returned⟩

def Checks.write : Prop :=
  Buffer → PowerDiagnostics.Text → ∀ (r : StringRendering) (s : Str) (y : String),
    Bytes s y → r.text.utf8ByteSize ≤ r.max_bytes.val →
    Continues (AppendsReturn (writeCalls r s y)) (r.write s) (.ok (outcome r y))

theorem write : Checks.write := by
  intro lib text r s y hy small
  have cap : r.max_bytes.val ≤ Usize.max := by scalar_tac
  obtain ⟨a, used, xlen⟩ := lib.used r.text (small.trans cap)
  obtain ⟨b, read, ylen⟩ := lib.size s
  let maximum := core.cmp.impls.OrdUsize.min r.max_bytes (IScalar.hcast .Usize core.num.Isize.MAX)
  have bound : maximum.val = capacity r := by simp [maximum, capacity, ceiling_cast]
  unfold StringRendering.write
  simp only [used, read, lift, Std.bind_ok, fits, xlen, ylen, length hy, outcome, writeCalls, appendCalls,
    decide_eq_true_eq, ← bound]
  split
  · rename_i good
    have physical : r.text.utf8ByteSize + y.utf8ByteSize ≤ byteCeiling :=
      good.trans (bound ▸ min_le_right _ _)
    rw [reserve_append lib r.text b (by rw [ylen, length hy]; exact physical), Std.bind_ok]
    intro out
    constructor
    · intro returned
      obtain ⟨z, appended, eq⟩ := NumberStorageProof.bind_returned returned
      rw [lib.append _ _ _ _ hy appended] at eq
      exact ⟨⟨⟨z, appended⟩, trivial⟩, eq⟩
    · rintro ⟨⟨⟨z, appended⟩, _⟩, eq⟩
      rw [appended, Std.bind_ok, lib.append _ _ _ _ hy appended, eq]
  · have diag := make text r.span (toStr "RESOURCE_LIMIT") "evaluation memory limit exceeded" (by rw [U32.max_eq]; decide)
    simp only [eval.state.memory_diagnostic, diag, Std.bind_ok, feelite.diagnostic.Diagnostic.at_operation,
      core.convert.IntoFrom.into, text.2.1, limit, Continues, AppendsReturn, true_and, iff_self, implies_true]

def Checks.number : Prop :=
  Buffer → PowerDiagnostics.Text → DecimalTextRenderingPremises.Contracts →
  ∀ (r : StringRendering) (n : Number), r.text.utf8ByteSize ≤ r.max_bytes.val →
    Publishable (RestatementView.value (stored n).1) → (IsNarrow n ∨ WideReads) →
    ∃ (codes : List Nat) (s : Str), Plain (RestatementView.value (stored n).1) codes ∧
      codes.length ≤ 41 ∧ Bytes s (String.ofList (codes.map Char.ofNat)) ∧
      let y := String.ofList (codes.map Char.ofNat)
      Continues (AppendsReturn (writeCalls r s y)) (r.advance (.Value (.Number n))) (.ok (outcome r y))

theorem number : Checks.number := by
  intro lib text c r n small hp reads
  obtain ⟨codes, out, s, plain, run, _, decoded, _, eq, _⟩ := bytes c n hp reads
  refine ⟨codes, s, plain, (plain_length hp plain).2, eq, ?_⟩
  simp only [StringRendering.advance, run, Std.bind_ok, decoded]
  exact write lib text r s _ eq small

end
end Feelite.RenderText

#print axioms Feelite.RenderText.write
#print axioms Feelite.RenderText.number
