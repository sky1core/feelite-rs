import ComparisonOperator
import LexerLiteral
import DecimalParse

namespace Feelite.DecimalLine

open Aeneas Aeneas.Std
open NumericLexer (initial move mark restOf Valid Library Leading Prefix)
open NumericWidth (Candidate Counting whole fraction remaining spelling)
open ComparisonCompile (Within)
open ArithmeticLiteral (written)
open AtomExtract.«syntax».token (Token CompileTokens)
open AtomExtract.«syntax».parser (Parser)
open NumberLiteral (FoldPremise actualFold)
open feelite.diagnostic (Span)
open alloc.vec (Vec)

noncomputable section

variable {s : Str} {a b : List U8}

theorem plain (tok : ArithmeticLiteral.Token s a b) (start : ∃ k, Candidate s.val k) :
    NumericLexer.Plain s.val := by
  obtain ⟨_, c, front, lo, hi⟩ := NumericLexer.atNumber s.val start
  apply ComparisonLexer.opPlain s c front (by omega) (by omega)
  have inside : c ∈ s.val := List.mem_of_getElem? front
  rw [tok.bytes, written, List.mem_append] at inside
  rcases inside with ha | hb
  · have := tok.wholeDigits c ha
    omega
  · split at hb
    · contradiction
    · rcases List.mem_cons.mp hb with rfl | tail
      · decide
      · have := tok.fractionDigits c tail
        omega

theorem scan (lib : Library) (leading : Leading) (numbers : Counting) (lookup : TokenCursor.Lookup)
    (bytes : ArithmeticLiteral.Library) (fold : FoldPremise actualFold) (text : PowerDiagnostics.Text)
    (valid : Valid s.val) (size : Within s) (tok : ArithmeticLiteral.Token s a b) :
    ∃ table span last, Scan s table span last := by
  obtain ⟨wholeEq, fracEq⟩ := parts tok
  have start : ∃ k, Candidate s.val k :=
    ⟨_, a, b, tok.wholeDigits, tok.fractionDigits, tok.nonempty, by rw [tok.bytes], rfl⟩
  have full : spelling s.val = s.val := by rw [spelling, wholeEq, fracEq, ← tok.bytes]
  have pos := ComparisonLexer.start valid
  obtain ⟨rest, cut, eq⟩ := pos.read lib
  have trivia := NumericLexer.noTrivia lib leading (initial s) rest cut
    (by rw [eq]; exact valid) (by rw [eq]; exact plain tok start)
  have ready : NumericLexer.Ready (initial s) := by
    refine ⟨pos.boundary, (ComparisonLexer.capacity size).1, pos.column, start, ?_⟩
    rw [pos.rest, full, List.drop_length]
    intro c h
    contradiction
  let empty := Vec.new String
  obtain ⟨raw, n, stop, col, next, read, _, endAt, _, range, _, useToken⟩ :=
    NumericLexer.literal lib numbers lookup bytes fold text _ _ empty trivia ready
  rw [pos.rest, full] at read
  have same : raw = s := by apply Slice.ext; exact read
  subst raw
  have eofPos : stop.val = s.val.length := by
    have width := range.length
    change 0 + s.val.length = stop.val at width
    omega
  have length : n.val = s.val.length := by
    change 0 + n.val = stop.val at endAt
    omega
  let span := mark (initial s) stop
  let last := move (initial s) stop col
  have path : Prefix (initial s) empty [⟨.Number s, span⟩] last empty :=
    .step next (by intro h; cases h) .empty
  have done := NumericLexer.eof lib leading last empty eofPos valid
  obtain ⟨table, scanned, sequence, _⟩ := NumericLexer.assembled path done (show 1 < Usize.max by scalar_tac)
  refine ⟨table, span, mark last stop, scanned, sequence, rfl, eofPos, rfl, rfl, eofPos, eofPos, ?_⟩
  intro p source ending place
  exact ⟨n, length, useToken p source ending place (by rw [source]; exact size)⟩

end
end Feelite.DecimalLine
