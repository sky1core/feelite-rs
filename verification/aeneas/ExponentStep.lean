import ExponentName
import PowerDiagnostics

namespace Feelite.NumericLexer

open Aeneas Aeneas.Std
open LexerExtract.«syntax».token (Lexer exponent_width)
open LexerExtract.«syntax».names (name_prefix_len name_prefix_len_loop ascii_name_char)
open NumericWidth (ascii Counting remaining whole fraction spelling)
open AtomExtract.«syntax».token (Token TokenKind)

noncomputable section

open WidthExtract.«syntax».token (numeric_width)
open BoundarySpec (Span)
open feelite.diagnostic (Diagnostic)
open LiteralExtract.number.literal (check_input_width MAX_DECIMAL_INPUT_BYTES)
open LexerExtract.«syntax».token (syntax_error)
open private make from PowerDiagnostics

def complaint (span : Span) (raw : Str) : Diagnostic :=
  if raw.val.length ≤ 41 then
    ⟨span, .Borrowed (toStr "SYNTAX_ERROR"), toStr "",
      toStr "exponent notation is not supported", none, toStr ""⟩
  else
    ⟨span, .Borrowed (toStr "INVALID_VALUE"), toStr "",
      toStr "numeric text exceeds 41 bytes", none, toStr ""⟩

def Branch (before l : Lexer) (text : alloc.vec.Vec String)
    (rest : Str) (finish longest : Usize) : Prop :=
  (longest.val ≤ finish.val → ∀ raw stop, prefixOf rest finish = .ok raw →
    l.offset + finish = Result.ok stop →
    before.next text = .ok (.Err (complaint (mark l stop) raw), l, text)) ∧
  (finish.val < longest.val → ∀ raw stop col k, prefixOf rest longest = .ok raw →
    l.offset + longest = Result.ok stop → count ⟨⟨raw, 0⟩⟩ = .ok k →
    l.column + k = Result.ok col →
    before.next text = .ok (.Ok ⟨.NameFragment, mark l stop⟩, move l stop col, text))

theorem exponentStep (lib : Library) (lit : ArithmeticLiteral.Library)
    (strings : PowerDiagnostics.Text) (before l : Lexer) (text : alloc.vec.Vec String)
    (rest tail : Str) (n d finish longest : Usize) (b : U8)
    (skip : before.skip_trivia = .ok (.Ok (), l))
    (start : suffix l.source l.offset = .ok rest)
    (valid : Valid rest.val) (head : rest.val[0]? = some b)
    (low : 46 ≤ b.val) (high : b.val ≤ 57)
    (run : numeric_width rest = .ok n) (positive : 0 < n.val)
    (after : suffix rest n = .ok tail)
    (exp : exponent_width tail = .ok (some d)) (total : n + d = Result.ok finish)
    (nameRun : name_prefix_len rest false = .ok longest) :
    Branch before l text rest finish longest := by
  have first := nameStop lib rest true valid (by
    intro a h
    cases Option.some.inj (head.symm.trans h)
    exact ⟨by omega, .inl (by omega), by omega, .inl (by omega), .inl rfl⟩)
  obtain ⟨c, it, next, val⟩ := lib.first rest b valid head (by omega)
  have asciiCh := lib.asciiChar c (by omega)
  have size := lib.size c (by omega)
  have q : c ≠ '?' := by
    intro eq
    subst c
    change 63 = b.val at val
    omega
  have quote : c ≠ '"' := by
    intro eq
    subst c
    change 34 = b.val at val
    omega
  have readBytes := lib.asBytes rest valid
  have pos : 1#usize ≤ n := positive
  unfold suffix fromIndex at start after
  unfold bytes at readBytes
  unfold Branch
  generalize actual : before.next text = result
  simp only [Lexer.next, skip, Std.uncurry_apply_pair, Std.bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, start, first, bne_self_eq_false,
    Bool.false_eq_true, not_false_eq_true, massert, ite_true, core.str.Str.chars, next,
    q, asciiCh, size, quote] at actual
  rw [readBytes, Std.bind_ok, run, Std.bind_ok] at actual
  simp only [pos, ite_true, Std.bind_ok, after, exp, total, nameRun] at actual
  subst result
  constructor
  · intro le raw stop read off
    have use : longest ≤ finish := le
    unfold prefixOf toIndex at read
    obtain ⟨i, length, value⟩ := lit.length raw
    have gt : i > MAX_DECIMAL_INPUT_BYTES ↔ 41 < raw.val.length := by
      unfold MAX_DECIMAL_INPUT_BYTES
      change 41 < i.val ↔ _
      rw [value]
    unfold ArithmeticLiteral.Len at length
    simp only [use, ite_true, read, Std.bind_ok, Lexer.span, off, mark, check_input_width,
      length, complaint, gt]
    by_cases short : raw.val.length ≤ 41
    · simp only [short, ite_true, Nat.not_lt.mpr short, ite_false, Std.bind_ok, syntax_error,
        make strings]
    · simp only [short, ite_false, Nat.lt_of_not_le short, ite_true, Std.bind_ok,
        AtomExtract.diagnosticOf, make strings]
  · intro gt raw stop col k read off nr inc
    have use : ¬longest ≤ finish := Nat.not_le.mpr gt
    unfold prefixOf toIndex at read
    unfold count at nr
    simp only [use, ite_false, Lexer.span, off, Std.bind_ok, read, nr, inc, mark, move]

end
end Feelite.NumericLexer
