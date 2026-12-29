import LexerNames

namespace Feelite.NumericLexer

open Aeneas Aeneas.Std
open LexerExtract.«syntax».token (Lexer exponent_width)
open LexerExtract.«syntax».names (name_prefix_len name_prefix_len_loop ascii_name_char)
open NumericWidth (ascii Counting remaining whole fraction spelling)
open AtomExtract.«syntax».token (Token TokenKind)

noncomputable section

open WidthExtract.«syntax».token (numeric_width)
open BoundarySpec (Span)

def mark (l : Lexer) (stop : Usize) : Span :=
  ⟨l.offset, stop, l.line, l.column⟩

def move (l : Lexer) (stop col : Usize) : Lexer :=
  {l with offset := stop, column := col}

theorem step (lib : Library) (before l : Lexer) (text : alloc.vec.Vec String)
    (rest tail raw : Str) (n stop col : Usize) (b : U8)
    (skip : before.skip_trivia = .ok (.Ok (), l))
    (start : suffix l.source l.offset = .ok rest)
    (valid : Valid rest.val) (head : rest.val[0]? = some b)
    (low : 46 ≤ b.val) (high : b.val ≤ 57)
    (run : numeric_width rest = .ok n) (positive : 0 < n.val)
    (after : suffix rest n = .ok tail)
    (endOk : Valid tail.val) (follow : Follower tail.val)
    (read : prefixOf rest n = .ok raw) (small : Ascii raw.val) (length : raw.val.length = n.val)
    (off : l.offset + n = Result.ok stop) (increment : l.column + n = Result.ok col) :
    before.next text = .ok (.Ok ⟨.Number raw, mark l stop⟩, move l stop col, text) := by
  have first := nameStop lib rest true valid (by
    intro a h
    cases Option.some.inj (head.symm.trans h)
    exact ⟨by omega, .inl (by omega), by omega, .inl (by omega), .inl rfl⟩)
  have last := nameStop lib tail false endOk follow
  have exponent := noExponent lib tail endOk follow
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
  obtain ⟨u, nr, sizeNr⟩ := lib.asciiCount raw small
  have same : u = n := (UScalar.eq_equiv ..).mpr (sizeNr.trans length)
  subst u
  have pos : 1#usize ≤ n := positive
  unfold suffix fromIndex at start after
  unfold prefixOf toIndex at read
  unfold bytes at readBytes
  unfold count at nr
  simp only [Lexer.next, skip, Std.uncurry_apply_pair, Std.bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, start, first, bne_self_eq_false,
    Bool.false_eq_true, not_false_eq_true, massert, ite_true, ite_false, core.str.Str.chars, next,
    q, asciiCh, size, quote]
  rw [readBytes, Std.bind_ok, run, Std.bind_ok]
  simp only [pos, ite_true, Std.bind_ok, after, exponent, last,
    bne_self_eq_false, Bool.false_eq_true, not_false_eq_true, read, Lexer.span, off, nr,
    increment, mark, move]

end
end Feelite.NumericLexer
