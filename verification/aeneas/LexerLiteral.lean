import LexerNumber
import CursorNumber

namespace Feelite.NumericLexer

open Aeneas Aeneas.Std
open LexerExtract.«syntax».token (Lexer exponent_width)
open LexerExtract.«syntax».names (name_prefix_len name_prefix_len_loop ascii_name_char)
open NumericWidth (ascii Counting remaining whole fraction spelling)
open AtomExtract.«syntax».token (Token TokenKind)

noncomputable section

open AtomExtract.«syntax».parser (Parser)
open TokenCursor (Lookup Ends At Consumes)
open NumberLiteral (FoldPremise actualFold)
open AtomExtract.compile_options (MAX_SOURCE_BYTES)

def Checks.literal : Prop :=
  Library → Counting → Lookup → ArithmeticLiteral.Library → FoldPremise actualFold →
  PowerDiagnostics.Text → ∀ (before l : Lexer) (text : alloc.vec.Vec String),
    before.skip_trivia = .ok (.Ok (), l) → Ready l →
    ∃ raw n stop col,
      before.next text = .ok (.Ok ⟨.Number raw, mark l stop⟩, move l stop col, text) ∧
      raw.val = spelling (restOf l) ∧ 0 < n.val ∧
      l.offset.val + n.val = stop.val ∧ col.val = l.column.val + n.val ∧
      ArithmeticLiteral.Range l.source (mark l stop) raw ∧
      ArithmeticLiteral.Token raw (whole (restOf l)) (fraction (remaining (restOf l))) ∧
      ∀ p : Parser, p.source = l.source → Ends p → At p ⟨.Number raw, mark l stop⟩ →
        (∀ limit, MAX_SOURCE_BYTES = .ok limit → p.source.val.length ≤ limit.val) →
        Consumes p (mark l stop) raw (restOf l) n

theorem literal : Checks.literal := by
  intro lib counts lookup bytesLib fold diagnostic before l text skip ready
  obtain ⟨rest, raw, n, stop, col, run, read, slice, _, column, _⟩ :=
    next lib counts before l text skip ready
  obtain ⟨piece, token⟩ := NumericWidth.range counts read
  have eq : rest.val = restOf l := read.start
  rw [eq] at token
  refine ⟨raw, n, stop, col, run, slice, read.positive, read.stop, column, piece, token, ?_⟩
  intro p source last atToken _
  rw [← source] at read
  rw [← eq]
  exact TokenCursor.number lookup counts bytesLib fold diagnostic p _ raw rest n last atToken read

end
end Feelite.NumericLexer
