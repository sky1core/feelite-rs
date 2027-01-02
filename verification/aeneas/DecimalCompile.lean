import DecimalLine
import CompileDeclared
import DecimalCompilerLink
import ProgramSource
import CursorLookup
import Batteries.Tactic.OpenPrivate

namespace Feelite.DecimalLine

open Aeneas Aeneas.Std
open BoundarySpec (Number Holds)
open DecimalStorage (Fits)
open AtomExtract.«syntax».parser (parse_declared)
open AtomExtract.«syntax».token (CompileTokens)
open CompileExtract.program (compile compile_with_options parse_input parse ParsedExpression read_source)
open ProgramExtract.program (Program SourceRecord)
open ProgramExtract.environment (Environment)
open ProgramProof (Inputs Handlers read)
open feelite.alloc.rcs.arc (Arc)
open feelite.diagnostic (Span Diagnostic)
open ArithmeticLiteral (Admitted meaning leaf Spelled)
open ComparisonCompile (Bytes Within Storage refOf openFields empty copied blank intoText)
open NumericLexer (Valid)
open NumberLiteral (FoldPremise actualFold)
open PrepareInput (ArcClone environment_clone)
open LinearDecimalExtract.eval.linear (LinearProgram)
open private all from CompileDeclared

noncomputable section

variable {s : Str} {a b : List U8} {table : CompileTokens} {span last : Span}
  {env : Environment} {names : Slice (Arc Str)} {shapes : Slice AtomExtract.host_shapes.Shape}
  (namesRead : refOf env.names = .ok names) (shapesRead : refOf env.shapes = .ok shapes)

include namesRead shapesRead in
theorem rejected (utf : Bytes) (lexer : NumericLexer.Library) (storage : Storage)
    (valid : Valid s.val) (size : Within s) (seen : LexerExtract.scan s = .ok (.Ok table))
    {cb : Handlers} (callbacks : refOf env.callbacks = .ok cb)
    {d : Diagnostic} (err : parse_declared s table names shapes cb = .ok (.Err d)) :
    compile env s = .ok (.Err (ProgramProof.mark none d)) := by
  have applied := (storage.mapSome openFields env
    (empty (Arc Str), empty AtomExtract.host_shapes.Shape,
      empty AtomExtract.host_callbacks.ValidHostFunction) ()).trans
    (ComparisonCompile.fields namesRead shapesRead callbacks)
  unfold openFields at applied
  rw [ComparisonCompile.basic utf lexer env s valid]
  simp only [compile_with_options, CompileExtract.program.parse, parse_input, ComparisonCompile.options utf s valid size, Std.bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, seen, core.result.Result.map_err, all, applied,
    Std.uncurry_apply_pair, core.option.Option.map, err,
    parse_input.closure_2.Insts.CoreOpsFunctionFnOnceTupleDiagnosticDiagnostic,
    parse_input.closure_2.Insts.CoreOpsFunctionFnOnceTupleDiagnosticDiagnostic.call_once,
    ProgramProof.label d none copied, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, Std.bind_tc_ok]

structure Library : Prop where
  utf : Bytes
  lexer : NumericLexer.Library
  leading : NumericLexer.Leading
  counts : NumericWidth.Counting
  access : TokenCursor.Access
  bytes : ArithmeticLiteral.Library
  fold : FoldPremise actualFold
  text : PowerDiagnostics.Text
  pops : ComparisonParser.Pops
  storage : Storage
  clone : ArcClone

def Error (env : Environment) (span : Span) (s code cause : Str) : Prop :=
  ∃ msg, compile env s = .ok (.Err ⟨span, .Borrowed code, toStr "", msg, none, cause⟩)

def Compiled (env : Environment) (s : Str) (a b : List U8) (span : Span)
    (p : Program) (n : Number) : Prop :=
  compile env s = .ok (.Ok p) ∧ LinearProgram.lower ⟨leaf span n, alloc.vec.Vec.new _⟩ = .ok p.program ∧ p.environment = some env ∧
  read_source p = .ok s ∧ (∃ i : Inputs p, i.source.source_id = none ∧ i.text = s) ∧
  Holds (RestatementView.stored n) (meaning a b) ∧ (RestatementView.stored n).2 = .Ok () ∧
  RestatementView.IsNarrow n ∧
  Spelled s (leaf span n) (toStr "evaluate") (.ok (meaning a b))

def Decision (env : Environment) (s : Str) (a b : List U8) (span : Span) : Prop :=
  (41 < s.val.length ∨ 38 < a.length ∨ 38 < b.length →
    Error env span s (toStr "INVALID_VALUE") (toStr "")) ∧
  (s.val.length ≤ 41 → a.length ≤ 38 → b.length ≤ 38 → ¬ Fits 38 (meaning a b) →
    Error env span s (toStr "NUMBER_OVERFLOW") (toStr "DMN-1.6/numeric-semantics")) ∧
  (Admitted s a b → ∃ p n, Compiled env s a b span p n)

theorem ascii {xs : List U8} (small : NumericLexer.Ascii xs) : Valid xs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨cs, tail⟩ := ih (fun y h => small y (List.mem_cons_of_mem _ h))
    have bound := small x (by simp)
    have val : (Char.ofNat x.val).val.toNat = x.val := by
      change (Char.ofNat x.val).toNat = _
      rw [Char.toNat_ofNat, ite_eq_left (show Nat.isValidChar x.val from .inl (by omega))]
    have code : (String.utf8EncodeChar (Char.ofNat x.val)).map UInt8.toNat = [x.val] := by
      simp only [String.utf8EncodeChar, val, ite_eq_left (show x.val ≤ 127 by omega),
        List.map_cons, List.map_nil, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show x.val < 256 by omega)]
    refine ⟨Char.ofNat x.val :: cs, ?_⟩
    rw [List.map_cons, tail, Identifier.encoded, Identifier.encoded, List.flatMap_cons, code]
    rfl

theorem valid (tok : ArithmeticLiteral.Token s a b) : Valid s.val := by
  obtain ⟨left, right⟩ := parts tok
  have full : NumericWidth.spelling s.val = s.val := by rw [NumericWidth.spelling, left, right, ← tok.bytes]
  apply ascii
  intro d h
  have := NumericLexer.digits s.val d (by rw [full]; exact h)
  omega

def Checks.literal : Prop :=
  Library → ∀ {env : Environment} {names : Slice (Arc Str)} {shapes : Slice AtomExtract.host_shapes.Shape},
    refOf env.names = .ok names → refOf env.shapes = .ok shapes →
  ∀ {s : Str} {a b : List U8}, Within s → ArithmeticLiteral.Token s a b →
    ∃ table span last, Scan s table span last ∧ Decision env s a b span

theorem literal : Checks.literal := by
  intro lib env names shapes namesRead shapesRead s a b size token
  have valid := valid token
  have lookup := TokenCursor.lookup lib.access
  obtain ⟨table, span, last, sc⟩ :=
    scan lib.lexer lib.leading lib.counts lookup lib.bytes lib.fold lib.text valid size token
  obtain ⟨cb, callbacks, deref⟩ := lib.storage.handlers env.callbacks
  obtain ⟨wide, outside, good⟩ := parse lookup lib.pops token sc names shapes cb
  refine ⟨table, span, last, sc, ?_, ?_, ?_⟩
  · intro large
    obtain ⟨msg, bad⟩ := wide large
    exact ⟨msg, rejected namesRead shapesRead lib.utf lib.lexer lib.storage valid size sc.scanned callbacks bad⟩
  · intro width first second beyond
    obtain ⟨msg, bad⟩ := outside width first second beyond
    exact ⟨msg, rejected namesRead shapesRead lib.utf lib.lexer lib.storage valid size sc.scanned callbacks bad⟩
  · intro admitted
    obtain ⟨n, ok, value, check, narrow, origin⟩ := good admitted
    have copy : LinearDecimalExtract.number.Number.Insts.CoreCloneClone.clone n = .ok n := by
      cases n with
      | Narrow n => exact DecimalProgram.copy (.Narrow n)
      | Wide _ => exact False.elim narrow
    have lowered := DecimalProgram.lowering (leaf span n) n rfl (brackets := alloc.vec.Vec.new _)
    rw [copy, Std.bind_ok] at lowered
    obtain ⟨p, run, program, bound, content, i, id, text⟩ :=
      ComparisonCompile.source namesRead shapesRead lib.utf lib.lexer lib.storage lib.clone
        valid size sc.scanned callbacks deref ok lowered
    exact ⟨p, n, run, program ▸ lowered, bound, content, ⟨i, id, text⟩,
      value, check, narrow, origin⟩

end
end Feelite.DecimalLine

#print axioms Feelite.DecimalLine.literal
