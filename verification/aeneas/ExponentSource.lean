import ExponentSpelling
import ExponentStep
import LiteralAtom

namespace Feelite.NumericLexer

open Aeneas Aeneas.Std
open LexerExtract.«syntax».token (Lexer exponent_width)
open LexerExtract.«syntax».names (name_prefix_len name_prefix_len_loop ascii_name_char)
open NumericWidth (ascii Counting remaining whole fraction spelling)
open AtomExtract.«syntax».token (Token TokenKind)

noncomputable section

open NumberInputs (checked)
open NumericWidth (Candidate Counts)

def Input (s : List U8) (e : U8) (xs ys : List U8) : Prop :=
  (∃ k, Candidate s k) ∧ s.drop (spelling s).length = e :: xs ∧ Marker e ∧
    AfterSign xs ys ∧ 0 < (whole ys).length

def written (s : List U8) (e : U8) (xs ys : List U8) :=
  spelling s ++ exponentPart e xs ys

def Checks.exponent : Prop :=
  Library → Counting → ArithmeticLiteral.Library → Counts expOps → Stripping →
  PowerDiagnostics.Text → ∀ (before l : Lexer) (text : alloc.vec.Vec String)
  (e : U8) (xs ys : List U8),
    before.skip_trivia = .ok (.Ok (), l) → Boundary l.source.val l.offset.val →
    Input (restOf l) e xs ys → Stops (written (restOf l) e xs ys) (remaining ys) →
    ∃ raw stop, raw.val = written (restOf l) e xs ys ∧
      stop.val = l.offset.val + raw.val.length ∧ ArithmeticLiteral.Range l.source (mark l stop) raw ∧
      before.next text = .ok (.Err (complaint (mark l stop) raw), l, text)

theorem exponent : Checks.exponent := by
  intro lib counts lit cnt strips strings before l text e xs ys skip boundary input stop
  obtain ⟨rest, start, h⟩ := lib.right _ _ boundary
  have valid : Valid rest.val := h.symm ▸ boundary.2.2
  have hd : rest.val = restOf l := h
  rw [← hd] at input stop
  obtain ⟨number, tailEq, letter, sign, nz⟩ := input
  obtain ⟨n, run, len⟩ := NumericWidth.matched counts rest
  have positive : 0 < n.val := by
    obtain ⟨k, left⟩ := number
    obtain ⟨pos, le⟩ := NumericWidth.candidate left
    exact len.symm ▸ pos.trans_le le
  obtain ⟨small, b, head, low, high⟩ := atNumber _ number
  have left : rest.val.take n.val = spelling rest.val := by
    rw [len]
    exact (List.prefix_iff_eq_take.mp (NumericWidth.piece _)).symm
  have inside : n.val ≤ rest.val.length := len.trans_le (NumericWidth.piece rest.val).length_le
  have first := cut valid inside (by rw [left]; exact small)
  obtain ⟨tail, after, tv⟩ := lib.right rest n first
  have endOk : Valid tail.val := tv.symm ▸ first.2.2
  have suffixEq : tail.val = e :: xs := by rw [tv, len, tailEq]
  obtain ⟨d, exp, amount, _⟩ := (width lit cnt strips tail endOk suffixEq letter sign).2 nz
  obtain ⟨part, size⟩ := exponentPart_eq e sign
  have spine : written rest.val e xs ys ++ remaining ys = rest.val := by
    rw [written, List.append_assoc, part, ← suffixEq, tv, ← left, List.take_append_drop]
  have asciiRaw : Ascii (written rest.val e xs ys) := by
    intro u mem
    exact (List.mem_append.mp mem).elim (small u) (exponentAscii letter sign u)
  have actual : n.val + d.val = (written rest.val e xs ys).length := by
    rw [written, List.length_append, len, size, amount, suffixEq]
  have pre : written rest.val e xs ys <+: rest.val := ⟨_, spine⟩
  have limit := actual.trans_le pre.length_le
  obtain ⟨finish, add, full⟩ := checked (UScalar.add_spec (x := n) (y := d)
    (by rw [UScalar.max_USize_eq]; exact limit.trans rest.property))
  have length : finish.val = (written rest.val e xs ys).length := full.trans actual
  have slice : rest.val.take finish.val = written rest.val e xs ys := by
    rw [length]
    exact (List.prefix_iff_eq_take.mp pre).symm
  have within := length.trans_le pre.length_le
  obtain ⟨raw, read, rv⟩ := lib.left rest finish (cut valid within (by rw [slice]; exact asciiRaw))
  obtain ⟨longest, nameRun, le⟩ := stops lib rest valid _ _ spine asciiRaw stop
  have enough : l.offset.val + finish.val ≤ l.source.val.length := by
    have := boundary.1
    rw [h, List.length_drop] at within
    omega
  obtain ⟨last, off, lastEq⟩ := checked (UScalar.add_spec (x := l.offset) (y := finish)
    (by rw [UScalar.max_USize_eq]; exact enough.trans l.source.property))
  have final := exponentStep lib lit strings before l text rest tail n d finish longest b
    skip start valid head low high run positive after exp add nameRun
  have sizeRaw : raw.val.length = finish.val := by rw [rv, slice, length]
  refine ⟨raw, last, by rw [rv, slice, hd], by rw [sizeRaw, lastEq], ?_,
    final.1 (by rw [length]; exact le) raw last read off⟩
  change ArithmeticLiteral.Range l.source ⟨l.offset, last, l.line, l.column⟩ raw
  exact ⟨by simp [sizeRaw, lastEq], by simpa [lastEq] using enough,
    by simp only [← h, sizeRaw, ← rv]⟩

end
end Feelite.NumericLexer
