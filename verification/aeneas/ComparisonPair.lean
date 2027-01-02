import ComparisonFrames
import ComparisonInput
import DeclaredName
import DeclaredHead

namespace Feelite.ComparisonParser

open Aeneas Aeneas.Std
open AtomExtract.«syntax».parser (Parser parse_declared)
open AtomExtract.«syntax».parser.entry (Head TailProgress ExpressionFrame PendingHead)
open AtomExtract.«syntax».parser.entry.Parser
  (arithmetic_head arithmetic_tail expression expression_head tail_until_invocation resume_expression)
open AtomExtract.«syntax».token (CompileTokens Token TokenKind)
open OutcomeCall.«syntax».ast (Expr ParsedTree)
open feelite.diagnostic (Span)
open alloc.vec (Vec)
open BinaryExtract.eval (OrderedComparison)
open NumericDispatch (token)
open TokenCursor (Lookup Ends At current advance result)

noncomputable section

open PrepareInputExtract.environment (Environment)
open PrepareInput (InputIt Listed)
open DeclaredName (NamesShared host resolve_listed Separator)
open AtomExtract.«syntax».names (valid_declaration_name)
open OrderingEvaluation (Key)
open OutcomeCall.alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref (deref)
open AtomExtract.host_callbacks (ValidHostFunction)

variable {env : Environment} {ctx : PrepareInput.Lookup env}
  {s x y : Str} {first sep second last : Span} {o : OrderedComparison}
  {names : Slice Key} {table : CompileTokens}

def Operand (names : Slice Key) (t : Token) (value : Expr → Prop) : Prop :=
  ∀ {p : Parser} {next : Token} {ts : List Token},
    Rest names p (t :: next :: ts) → Separator next →
    ∃ q e, expression_head p = .ok (.Ok (.Ready e), q) ∧ Rest names q (next :: ts) ∧
      Simple e ∧ e.height = 1#u32 ∧ value e

def Ref (ctx : PrepareInput.Lookup env) (word : Str) (span : Span) (e : Expr) : Prop :=
  ∃ i k, ctx.Slot word i ∧ deref alloc.alloc.Global k = .ok word ∧ e = host span i k

theorem named (lookup : Lookup) (copy : NamesShared ctx.view)
    (valid : valid_declaration_name x = .ok true)
    (known : Listed ctx.view ctx.names x) :
    Operand ctx.names ⟨.Word x, first⟩ (Ref ctx x first) := by
  intro p tok ts rest ok
  obtain ⟨q, move, after⟩ := rest.move lookup (by intro eq; cases eq)
  obtain ⟨i, k, slot, read, _, run⟩ := resolve_listed ctx copy q after.declared after.empty after.closed
    first x known
  have head := DeclaredName.head valid (rest.read lookup) move (after.read lookup) ok after.stop run
  exact ⟨q, host first i k, head, after, .inr (.inl ⟨i, k, rfl⟩), rfl, i, k, slot, read, rfl⟩

def Tokens (table : CompileTokens) (a : Token) (o : OrderedComparison) (sep : Span)
    (b : Token) (last : Span) : Prop :=
  table.tokens.val = [a, ⟨.Operator (token o), sep⟩, b, ⟨.Eof, last⟩]

theorem pair {a b : Token} {left right : Expr → Prop} (lookup : Lookup) (pop : Pops)
    (lhs : Operand names a left) (rhs : Operand names b right)
    (stream : Tokens table a o sep b last)
    (source : Str) (shapes : Slice AtomExtract.host_shapes.Shape)
    (callbacks : Slice ValidHostFunction) :
    ∃ l r, left l ∧ right r ∧
      parse_declared source table names shapes callbacks =
        .ok (.Ok (⟨branch l o r, Vec.new _⟩ : ParsedTree)) := by
  let p := initial source table names shapes callbacks
  have start : Rest names p [a, ⟨.Operator (token o), sep⟩, b, ⟨.Eof, last⟩] := by
    refine ⟨rfl, rfl, stream, ⟨⟨.Eof, last⟩, ?_, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
    change table.tokens.val.getLast? = _
    unfold Tokens at stream
    rw [stream]
    rfl
  obtain ⟨q, l, leftHead, mid, ls, lh, valueL⟩ := lhs start (by trivial)
  obtain ⟨u, move, after⟩ := mid.move lookup (by intro eq; cases eq)
  obtain ⟨v, r, rightHead, endAt, rs, rh, valueR⟩ := rhs after (by trivial)
  have eof := endAt.read lookup
  have descendLeft := descend ls mid.outside (mid.read lookup) move (after.read lookup)
    after.member after.stop
  have make := create v o lh rh
  have resume := ascend pop rs eof endAt.stop endAt.member make
  have simple : Simple (branch l o r) := .inr (.inr ⟨token o, l, r, rfl⟩)
  have close := finish pop simple eof
  have run : expression p = .ok (.Ok (branch l o r), v) :=
    (beginTail empty 1#u8 leftHead).trans (descendLeft.trans
      ((beginTail _ _ rightHead).trans (resume.trans close)))
  simpa only [endAt.noBrackets] using
    (show ∃ l' r', left l' ∧ right r' ∧
      parse_declared source table names shapes callbacks = .ok (.Ok ⟨branch l' o r', v.brackets⟩)
      from ⟨l, r, valueL, valueR, success run eof⟩)

end
end Feelite.ComparisonParser
