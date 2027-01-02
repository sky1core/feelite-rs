import LexerCalls
import CursorNumber
import ComparisonFrames
import ComparisonInput

namespace Feelite.DecimalLine

open Aeneas Aeneas.Std
open BoundarySpec (Holds)
open DecimalStorage (Fits)
open AtomExtract.«syntax».parser (Parser parse_declared primary_exclusion)
open AtomExtract.«syntax».parser.entry (Head)
open AtomExtract.«syntax».parser.entry.Parser (arithmetic_head expression expression_head)
open AtomExtract.«syntax».token (CompileTokens)
open OutcomeCall.«syntax».ast (Expr ParsedTree)
open feelite.diagnostic (Span Diagnostic)
open ArithmeticLiteral (Admitted meaning leaf Spelled)
open ComparisonParser (Pops Rest initial beginTail empty finish success)
open OrderingEvaluation (Key)
open ArithmeticLiteral (written)
open NumericWidth (ascii whole fraction remaining)
open TokenCursor (At Ends Consumes)
open TokenCursor (Lookup)

noncomputable section

variable {s : Str} {a b : List U8} {table : CompileTokens} {span last : Span}
  {p q : Parser} {e : Expr} {d : Diagnostic} {names : Slice Key}
  {shapes : Slice AtomExtract.host_shapes.Shape} {cb : Slice AtomExtract.host_callbacks.ValidHostFunction}

theorem parts (tok : ArithmeticLiteral.Token s a b) :
    whole s.val = a ∧ fraction (remaining s.val) = b := by
  have left := tok.wholeDigits
  have right := tok.fractionDigits
  rw [tok.bytes]
  by_cases empty : b = []
  · subst b
    simp [written, remaining, NumericWidth.all _ left, fraction]
  · have dot : NumericWidth.ascii 46#u8 ≠ true := by decide
    have cut : whole (a ++ 46#u8 :: b) = a := by
      rw [NumericWidth.first _ _ left]
      simp only [whole, List.takeWhile_cons_of_neg dot, List.append_nil]
    simp only [written, empty, ↓reduceIte, remaining, cut, List.drop_left,
      fraction, NumericWidth.all _ right, and_self]

structure Scan (s : Str) (table : CompileTokens) (span last : Span) : Prop where
  scanned : LexerExtract.scan s = .ok (.Ok table)
  tokens : table.tokens.val = [⟨.Number s, span⟩, ⟨.Eof, last⟩]
  first : span.start.val = 0
  length : span.end.val = s.val.length
  line : span.line = 1#usize
  column : span.column = 1#usize
  finalStart : last.start.val = s.val.length
  finalEnd : last.end.val = s.val.length
  read : ∀ p : Parser, p.source = s → Ends p → At p ⟨.Number s, span⟩ →
    ∃ n : Usize, n.val = s.val.length ∧ Consumes p span s s.val n

theorem ready (current : p.current = .ok ⟨.Number s, span⟩)
    (run : p.atom = .ok (.Ok e, q)) :
    expression_head p = .ok (.Ok (.Ready e), q) := by
  simp only [expression_head, current, primary_exclusion, run, Std.bind_ok, Std.uncurry_apply_pair,
    core.result.Result.map, AtomExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleExprHead,
    AtomExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleExprHead.call_once,
    Head.Ready.constructor, Std.bind_tc_ok]

theorem refused (current : (initial s table names shapes cb).current = .ok ⟨.Number s, span⟩)
    (run : (initial s table names shapes cb).atom = .ok (.Err d, q)) :
    parse_declared s table names shapes cb = .ok (.Err d) := by
  let start := initial s table names shapes cb
  have head : expression_head start = .ok (.Err d, q) := by
    simp only [start, expression_head, current, primary_exclusion, run, Std.bind_ok, Std.uncurry_apply_pair,
      core.result.Result.map]
  have failed : expression start = .ok (.Err d, q) := by
    rw [expression, arithmetic_head]
    simp only [head, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      Std.bind_tc_ok]
  unfold start initial at failed
  simp only [parse_declared, failed, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
    Std.bind_tc_ok]

def Diagnosis (r : Result (core.result.Result ParsedTree Diagnostic)) (span : Span) (code cause : Str) : Prop :=
  ∃ msg, r = .ok (.Err ⟨span, .Borrowed code, toStr "", msg, none, cause⟩)

def Parsed (s : Str) (a b : List U8) (span : Span)
    (r : Result (core.result.Result ParsedTree Diagnostic)) : Prop :=
  (41 < s.val.length ∨ 38 < a.length ∨ 38 < b.length →
    Diagnosis r span (toStr "INVALID_VALUE") (toStr "")) ∧
  (s.val.length ≤ 41 → a.length ≤ 38 → b.length ≤ 38 → ¬ Fits 38 (meaning a b) →
    Diagnosis r span (toStr "NUMBER_OVERFLOW") (toStr "DMN-1.6/numeric-semantics")) ∧
  (Admitted s a b → ∃ n, r = .ok (.Ok ⟨leaf span n, alloc.vec.Vec.new _⟩) ∧ Holds (RestatementView.stored n) (meaning a b) ∧ (RestatementView.stored n).2 = .Ok () ∧
    RestatementView.IsNarrow n ∧
    Spelled s (leaf span n) (toStr "evaluate") (.ok (meaning a b)))

theorem parse (lookup : Lookup) (pop : Pops) (tok : ArithmeticLiteral.Token s a b)
    (sc : Scan s table span last) (names : Slice Key) (shapes : Slice AtomExtract.host_shapes.Shape)
    (cb : Slice AtomExtract.host_callbacks.ValidHostFunction) : Parsed s a b span (parse_declared s table names shapes cb) := by
  let start := initial s table names shapes cb
  have stream : Rest names start [⟨.Number s, span⟩, ⟨.Eof, last⟩] := by
    refine ⟨rfl, rfl, sc.tokens, ⟨⟨.Eof, last⟩, ?_, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
    change table.tokens.val.getLast? = _
    rw [sc.tokens]
    rfl
  have curr := stream.read lookup
  obtain ⟨width, length, consume⟩ := sc.read start rfl stream.ending stream.atFirst
  obtain ⟨left, right⟩ := parts tok
  simp only [TokenCursor.Consumes, left, right, length] at consume
  obtain ⟨i, next, _, _, wide, outside, good⟩ := consume
  refine ⟨?_, ?_, ?_⟩
  · intro large
    obtain ⟨msg, failed⟩ := wide large
    exact ⟨msg, refused curr failed⟩
  · intro len x y precision
    obtain ⟨msg, failed⟩ := outside len x y precision
    exact ⟨msg, refused curr failed⟩
  · intro admitted
    obtain ⟨n, ok, value, domain, narrow, spelled⟩ := good admitted
    let q := { start with cursor := i, leading_groups := false }
    have rest : Rest names q [⟨.Eof, last⟩] := by
      refine ⟨rfl, rfl, ?_, stream.ending, rfl, rfl, rfl, rfl, rfl⟩
      change table.tokens.val.drop i.val = _
      rw [sc.tokens, next]
      rfl
    have eof := rest.read lookup
    have tail := finish pop (e := leaf span n) (.inl ⟨n, rfl⟩) eof
    have run : expression start = .ok (.Ok (leaf span n), q) :=
      (beginTail empty 1#u8 (ready curr ok)).trans tail
    exact ⟨n, success run eof, value, domain, narrow, spelled⟩

end
end Feelite.DecimalLine
