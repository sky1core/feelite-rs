import ComparisonOperator
import ComparisonPair
import UnicodeSource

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

open NumericWidth (Counting)
open NumericLexer (Prefix initial eof assembled)
open ComparisonParser (Fits Tokens)
open Identifier (Contracts product Stops)
open ComparisonCompile (Within)

def printed : OrderedComparison → String
  | .Less => "<"
  | .LessOrEqual => "<="
  | .Greater => ">"
  | .GreaterOrEqual => ">="

theorem spelling (o : OrderedComparison) : Represents (label o).val (printed o).toList := by
  unfold Represents
  cases o <;> decide +kernel

theorem terminates (u : Unicode) (o : OrderedComparison) (cs : List Char) :
    Stops u ((printed o).toList ++ cs) := by
  cases o with
  | Less => exact (Identifier.operator_stops u cs).1
  | Greater => exact (Identifier.operator_stops u cs).2
  | LessOrEqual => exact (Identifier.operator_stops u ('=' :: cs)).1
  | GreaterOrEqual => exact (Identifier.operator_stops u ('=' :: cs)).2

variable {s x y : Str} {u : Unicode} {cy cx : List Char} {l : Lexer}

theorem operator (unicode : Contracts u product) (lib : Library) (leading : Leading)
    (search : Search) (numbers : Counting) (size : Within s)
    (o : OrderedComparison) (rhs : Name y cy)
    (pos : Position s l ((label o).val ++ y.val)) (text : Vec String) :
    ∃ off col, l.next text = .ok (.Ok ⟨.Operator (token o), mark l off⟩, move l off col, text) ∧
      Position s (move l off col) y.val ∧ Fits (mark l off) ∧
      Advanced l off col (label o).val.length (label o).val.length := by
  obtain ⟨rest, run, input⟩ := pos.read lib
  have sym : Valid (label o).val := ⟨_, spelling o⟩
  have after : Valid y.val := ⟨_, rhs.spelling⟩
  have valid : Valid rest.val := by rw [input]; exact valid_append sym after
  have endKey : Represents y.val (cy ++ []) := by rw [List.append_nil]; exact rhs.spelling
  have second := (rhs.starts unicode endKey).2
  have len := (glyph_eq o).2.1
  obtain ⟨off, col, addBytes, addChars, step⟩ := pos.step size len len.le
  obtain ⟨next, fits⟩ := pos.next size sym after len.le step
  exact ⟨off, col, readOperator lib leading search numbers l text rest o input second run valid
    addBytes addChars, next, fits, len ▸ step⟩

theorem Position.eof (pos : Position s l []) : l.offset.val = l.source.val.length := by
  have remaining := congrArg List.length pos.rest
  have bound := pos.boundary.1
  rw [restOf, List.length_drop, List.length_nil, pos.source] at remaining
  rw [pos.source]
  omega

def Located (span : Span) (start width column : ℕ) : Prop :=
  span.start.val = start ∧ span.end.val = start + width ∧
    span.line = 1#usize ∧ span.column.val = column

theorem line (unicode : Contracts u product) (lib : Library) (leading : Leading)
    (counts : Counts) (search : Search) (numbers : Counting)
    (o : OrderedComparison) (lhs : Name x cx) (rhs : Name y cy)
    (size : Within s) (written : s.val = x.val ++ (label o).val ++ y.val) :
    Valid s.val ∧ ∃ table a sep b last, LexerExtract.scan s = .ok (.Ok table) ∧
      Tokens table ⟨.Word x, a⟩ o sep ⟨.Word y, b⟩ last ∧
      Fits a ∧ Fits sep ∧ Fits b ∧
      Located a 0 x.val.length 1 ∧
      Located sep x.val.length (label o).val.length (1 + cx.length) ∧
      Located b (x.val.length + (label o).val.length) y.val.length
        (1 + cx.length + (label o).val.length) := by
  have after := (spelling o).join rhs.spelling
  have valid : Valid s.val := by
    rw [written, List.append_assoc]
    exact ⟨_, lhs.spelling.join after⟩
  have pos := start valid
  rw [written, List.append_assoc] at pos
  let text := Vec.new String
  obtain ⟨i, c, first, mid, fitA, widthA⟩ :=
    lhs.read unicode lib leading counts size pos after (terminates u o cy) text
  obtain ⟨j, d, next, remaining, fitSep, widthSep⟩ :=
    operator unicode lib leading search numbers size o rhs mid text
  rw [← List.append_nil y.val] at remaining
  obtain ⟨k, e, third, atEnd, fitB, widthB⟩ :=
    rhs.read unicode lib leading counts size remaining (tail := []) rfl (Identifier.eof_stops u) text
  let a := mark (initial s) i
  let sep := mark (move (initial s) i c) j
  let b := mark (move (move (initial s) i c) j d) k
  let last := move (move (move (initial s) i c) j d) k e
  let ts : List Token := [⟨.Word x, a⟩, ⟨.Operator (token o), sep⟩, ⟨.Word y, b⟩]
  have path : Prefix (initial s) text ts last text :=
    .step first (by intro h; cases h) (.step next (by intro h; cases h)
      (.step third (by intro h; cases h) .empty))
  have done := eof lib leading last text atEnd.eof valid
  have room : ts.length < Usize.max := by change 3 < Usize.max; scalar_tac
  obtain ⟨table, scan, sequence, _⟩ := assembled path done room
  have iSize : i.val = x.val.length := (widthA.off.trans (Nat.zero_add _))
  have cSize : c.val = 1 + cx.length := widthA.inc
  have jSize : j.val = x.val.length + (label o).val.length :=
    widthSep.off.trans (congrArg (· + (label o).val.length) iSize)
  have dSize : d.val = 1 + cx.length + (label o).val.length :=
    widthSep.inc.trans (congrArg (· + (label o).val.length) cSize)
  refine ⟨valid, table, a, sep, b, mark last last.offset, scan, sequence, fitA, fitSep, fitB,
    ⟨rfl, widthA.off, rfl, rfl⟩, ⟨iSize, jSize, rfl, cSize⟩, jSize, ?_, rfl, dSize⟩
  exact widthB.off.trans (congrArg (· + y.val.length) jSize)

end
end Feelite.ComparisonLexer
