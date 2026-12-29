import ComparisonPairs

namespace Feelite.ComparisonLexer

open Aeneas Aeneas.Std
open NumericLexer (mark move restOf Valid Boundary suffix prefixOf Plain Library Leading)
open LexerExtract.«syntax».token (Lexer)
open AtomExtract.«syntax».token (Token TokenKind)
open BinaryExtract.eval (OrderedComparison)
open NumericDispatch (label token)
open Identifier (Unicode encoded)
open NumberInputs (checked)
open alloc.vec (Vec)
open feelite.diagnostic (Span)

noncomputable section

open OperandCall.«syntax».ast (Op)
open LexerExtract.core.str.Str (starts_with)
open NumericLexer (Ascii)

open NumericWidth (ascii Counting remaining whole fraction spelling)
open WidthExtract.«syntax».token (numeric_width)
open NumericLexer (NoBom noTrivia nameStop fromIndex toIndex bytes count cut)

def glyph : OrderedComparison → Char
  | .Less | .LessOrEqual => '<'
  | .Greater | .GreaterOrEqual => '>'

def bytesWide : OrderedComparison → Usize
  | .Less | .Greater => 1#usize
  | .LessOrEqual | .GreaterOrEqual => 2#usize

def firstByte : OrderedComparison → U8
  | .Less | .LessOrEqual => 60#u8
  | .Greater | .GreaterOrEqual => 62#u8

theorem glyph_eq (o : OrderedComparison) :
    (glyph o).toNat = (firstByte o).val ∧
    (bytesWide o).val = (label o).val.length ∧
    (label o).val[0]? = some (firstByte o) := by
  cases o <;> decide +kernel

theorem limits (o : OrderedComparison) :
    60 ≤ (firstByte o).val ∧ (firstByte o).val ≤ 62 := by
  cases o <;> decide

theorem nonDigit (counts : Counting) (s : Str) {o : OrderedComparison} {tail : List U8}
    (input : s.val = firstByte o :: tail) : numeric_width s = .ok 0#usize := by
  obtain ⟨n, run, len⟩ := NumericWidth.matched counts s
  have small := (limits o).1
  have no : ascii (firstByte o) ≠ true := by simp [ascii]; omega
  have dot : firstByte o ≠ 46#u8 := by cases o <;> decide
  have empty : spelling s.val = [] := by
    simp [input, spelling, remaining, whole, List.takeWhile_cons_of_neg no, fraction, dot,
      ArithmeticLiteral.written]
  have zero : n = 0#usize := (UScalar.eq_equiv ..).mpr (len.trans (by rw [empty]; rfl))
  exact zero ▸ run

theorem opPlain (s : Str) (b : U8) (head : s.val[0]? = some b)
    (low : 32 < b.val) (small : b.val < 128) (slash : b.val ≠ 47) :
    Plain s.val := by
  refine ⟨?_, ?_⟩
  · rintro ⟨rest, eq⟩
    have h := congrArg (fun xs : List Nat => xs[0]?) eq
    simp [head] at h
    omega
  · intro v hv
    rw [Option.some.inj (hv.symm.trans head)]
    exact ⟨low, slash⟩

theorem readOperator (lib : Library) (leading : Leading) (search : Search) (counts : Counting)
    (l : Lexer) (text : Vec String) (s : Str) (o : OrderedComparison) {tail : List U8}
    (input : s.val = (label o).val ++ tail) (second : ∀ b, tail[0]? = some b → b.val ≠ 61)
    (start : suffix l.source l.offset = .ok s) (valid : Valid s.val)
    {stop col : Usize} (off : l.offset + bytesWide o = Result.ok stop)
    (inc : l.column + bytesWide o = Result.ok col) :
    l.next text = .ok (.Ok ⟨.Operator (token o), mark l stop⟩, move l stop col, text) := by
  have range := limits o
  obtain ⟨other, _⟩ := List.getElem?_eq_some_iff.mp (glyph_eq o).2.2
  have head : s.val[0]? = some (firstByte o) := by
    rw [input, List.getElem?_append_left other, (glyph_eq o).2.2]
  have skip := noTrivia lib leading l s start valid (opPlain s _ head (by omega) (by omega) (by omega))
  have word := nameStop lib s true valid (by
    intro b h
    cases Option.some.inj (head.symm.trans h)
    exact ⟨by omega, .inl (by omega), by omega, .inl (by omega), .inl rfl⟩)
  obtain ⟨c, iter, next, value⟩ := lib.first s (firstByte o) valid head (by omega)
  have same : c = glyph o := Char.toNat_inj.mp (value.trans (glyph_eq o).1.symm)
  subst c
  have asciiCh := lib.asciiChar _ (value.trans_lt (by omega : (firstByte o).val < 128))
  have size := lib.size _ (value.trans_lt (by omega : (firstByte o).val < 128))
  have q : glyph o ≠ '?' := by cases o <;> decide
  have quote : glyph o ≠ '"' := by cases o <;> decide
  have readBytes := lib.asBytes s valid
  have width := (glyph_eq o).2.1
  have portion : s.val.take (bytesWide o).val = (label o).val := by rw [input, width, List.take_left]
  have boundary : Boundary s.val (bytesWide o).val := cut valid
    (by rw [input, width]; simp) (by rw [portion]; exact ascii_label o)
  obtain ⟨piece, read, raw⟩ := lib.left s (bytesWide o) boundary
  have part := raw.trans portion
  obtain ⟨n, countOne, length⟩ := lib.asciiCount piece (by rw [part]; exact ascii_label o)
  have one : n = bytesWide o := (UScalar.eq_equiv ..).mpr (by rw [length, part, width])
  subst n
  have zero := nonDigit counts s (o := o) (tail := s.val.drop 1) (by
    have eq := List.take_append_drop 1 s.val
    have one : s.val.take 1 = [firstByte o] := by
      cases hs : s.val with
      | nil => rw [hs] at head; cases head
      | cons x xs => rw [hs] at head; cases Option.some.inj head; rfl
    rw [one] at eq
    exact eq.symm)
  obtain ⟨it, last, into, searched⟩ := comparison_find search o s tail valid input second
  unfold arrayIter comparisons at into
  unfold find iterate test at searched
  rw [← (glyph_eq o).2.1] at searched
  unfold suffix fromIndex at start
  unfold prefixOf toIndex at read
  unfold bytes at readBytes
  unfold count at countOne
  simp only [Lexer.next, skip, Std.uncurry_apply_pair, Std.bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, start, word, bne_self_eq_false,
    Bool.false_eq_true, not_false_eq_true, massert, ite_true, ite_false, core.str.Str.chars, next,
    q, asciiCh, size, quote]
  rw [readBytes, Std.bind_ok, zero, Std.bind_ok]
  have miss : ¬ 1#usize ≤ 0#usize := by decide
  simp only [miss, ite_false, into, searched, Std.bind_ok, Std.uncurry_apply_pair]
  cases o <;> simp only [bytesWide] at off read countOne inc ⊢ <;>
    simp [glyph, token, Lexer.span, off, read, countOne, inc, mark, move]

end
end Feelite.ComparisonLexer
