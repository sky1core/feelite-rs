import NumericDispatch
import ParserCalls
import CursorAdvance
import OrderingKey

namespace Feelite.ComparisonParser

open Aeneas Aeneas.Std
open AtomExtract.«syntax».parser (Parser parse_declared)
open AtomExtract.«syntax».parser.entry.Parser (expression)
open AtomExtract.«syntax».token (CompileTokens Token)
open OutcomeCall.«syntax».ast (Expr)
open feelite.diagnostic (Span Diagnostic)
open alloc.vec (Vec)
open TokenCursor (Lookup Ends At current advance)

noncomputable section

open AtomExtract.host_callbacks (ValidHostFunction)
open OrderingEvaluation (Key)
open AtomExtract.«syntax».parser (LocalScope)

def initial (s : Str) (table : CompileTokens) (names : Slice Key) (shapes : Slice AtomExtract.host_shapes.Shape)
    (callbacks : Slice ValidHostFunction) : Parser :=
  ⟨s, table, 0#usize, Vec.new LocalScope, Vec.new LocalScope, none, true, none, none, none,
    names, shapes, callbacks, Vec.new _, Vec.new _, .Whole⟩

variable {s : Str} {table : CompileTokens} {names : Slice Key} {shapes : Slice AtomExtract.host_shapes.Shape}
  {callbacks : Slice ValidHostFunction} {q : Parser} {e : Expr} {d : Diagnostic} {ending : Span}

theorem success (run : expression (initial s table names shapes callbacks) = .ok (.Ok e, q))
    (eof : q.current = .ok ⟨.Eof, ending⟩) :
    parse_declared s table names shapes callbacks = .ok (.Ok ⟨e, q.brackets⟩) := by
  unfold initial at run
  simp only [parse_declared, run, Std.bind_ok, Std.uncurry_apply_pair,
    core.result.Result.Insts.CoreOpsTry.branch, eof]


section

def Fits (pos : Span) : Prop := pos.start.val ≤ U32.max ∧ pos.end.val ≤ U32.max

structure Rest (names : Slice OrderingEvaluation.Key) (p : Parser) (ts : List Token) : Prop where
  declared : p.declarations = names
  empty : p.scopes.val = []
  remaining : p.tokens.tokens.val.drop p.cursor.val = ts
  ending : Ends p
  outside : p.first_top_function = none
  stop : p.expression_stop = none
  member : p.membership_group = none
  closed : p.open_brackets.val = []
  noBrackets : p.brackets = Vec.new _

variable {names : Slice OrderingEvaluation.Key} {p q : Parser} {ts : List Token} {tok : Token}

theorem Rest.atFirst (r : Rest names p (tok :: ts)) : At p tok := by
  have head : (p.tokens.tokens.val.drop p.cursor.val)[0]? = some tok := by rw [r.remaining]; rfl
  simpa only [List.getElem?_drop, Nat.add_zero, At] using head

theorem Rest.read (r : Rest names p (tok :: ts)) (lookup : Lookup) :
    p.current = .ok tok := current lookup r.atFirst

theorem Rest.move (r : Rest names p (tok :: ts)) (lookup : Lookup) (more : tok.kind ≠ .Eof) :
    ∃ next, p.bump = .ok (tok, next) ∧ Rest names next ts := by
  obtain ⟨i, run, _, _, after⟩ := advance lookup p tok r.ending r.atFirst
  refine ⟨_, run, r.declared, r.empty, ?_, r.ending, r.outside, r.stop, r.member, r.closed, r.noBrackets⟩
  change p.tokens.tokens.val.drop i.val = ts
  rw [after more, ← List.drop_drop, r.remaining]
  rfl

end
end
end Feelite.ComparisonParser
