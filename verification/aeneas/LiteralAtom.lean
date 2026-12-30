import AtomCalls
import LiteralDecision
import RestatementView
import PowerDiagnostics

namespace Feelite.ArithmeticLiteral

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage
open LiteralExtract.number.literal (digits LiteralFailure)
open NumberLiteral (FoldPremise actualFold)
open feelite.number.literal (DecimalDigits)
open feelite.diagnostic (Diagnostic)
open OutcomeCall.«syntax».ast (Expr)
open AtomExtract.«syntax».parser (Parser)
open AtomExtract (diagnosticOf)
open private make from PowerDiagnostics

noncomputable section

variable {p next : Parser} {span : Span} {raw : Str} {n : Number} {d : DecimalDigits}
  {whole frac : List U8}

def Bumps (p next : Parser) (span : Span) (raw : Str) : Prop :=
  p.bump = .ok (⟨.Number raw, span⟩, next)

def Rejected (p next : Parser) (span : Span) (code cause : Str) : Prop :=
  ∃ message, p.atom = .ok (.Err ⟨span, .Borrowed code, toStr "", message, none, cause⟩, next)

private abbrev mapper :=
  Parser.atom.closure.Insts.CoreOpsFunctionFnOnceTupleLiteralFailureDiagnostic

private theorem report {reason : LiteralFailure} {diag : Diagnostic} (bump : Bumps p next span raw)
    (run : digits raw .Bare = .ok (.Err reason)) (output : diagnosticOf reason span = .ok diag) :
    p.atom = .ok (.Err diag, next) := by
  have mapped : core.result.Result.map_err mapper (.Err reason : core.result.Result DecimalDigits _)
      span = .ok (.Err diag) := by
    change (do
      let result ← diagnosticOf reason span
      .ok (.Err result : core.result.Result DecimalDigits Diagnostic)) = _
    simp only [output, Std.bind_tc_ok]
  unfold Bumps at bump
  unfold mapper at mapped
  simp only [Parser.atom, bump, Std.bind_ok, Std.uncurry_apply_pair, run, mapped,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, Std.bind_tc_ok]

private theorem invalid (text : PowerDiagnostics.Text) (bump : Bumps p next span raw)
    (why : digits raw .Bare = .ok (.Err .TooLong) ∨
      digits raw .Bare = .ok (.Err .TooManyWrittenDigits)) :
    Rejected p next span (toStr "INVALID_VALUE") (toStr "") := by
  rcases why with long | written
  · refine ⟨toStr "numeric text exceeds 41 bytes", report bump long ?_⟩
    simp only [diagnosticOf, make text]
  · refine ⟨toStr "numeric text exceeds 38 written digits in the integer or fractional part",
      report bump written ?_⟩
    simp only [diagnosticOf, make text]

private theorem outside (text : PowerDiagnostics.Text) (bump : Bumps p next span raw)
    (why : digits raw .Bare = .ok (.Err .OutsideNumericDomain)) :
    Rejected p next span (toStr "NUMBER_OVERFLOW") (toStr "DMN-1.6/numeric-semantics") := by
  refine ⟨toStr "the numeric value is outside the supported range", report bump why ?_⟩
  simp only [diagnosticOf, feelite.number.NUMERIC_RANGE_MESSAGE, make text, Diagnostic.with_cause, AtomExtract.number.literal.DECIMAL_CAUSE, core.convert.IntoFrom.into, text.2.1, Std.bind_ok]

def leaf (span : Span) (n : Number) :=
  Expr.mk span (.Number n) 1#u32

private theorem parsed (bump : Bumps p next span raw)
    (read : digits raw .Bare = .ok (.Ok d)) (built : d.into_number = .ok n) :
    p.atom = .ok (.Ok (leaf span n), next) := by
  have mapped : core.result.Result.map_err mapper (.Ok d) span = .ok (.Ok d) := rfl
  unfold Bumps at bump
  unfold mapper at mapped
  simp only [Parser.atom, bump, Std.bind_ok, Std.uncurry_apply_pair, read, mapped,
    core.result.Result.Insts.CoreOpsTry.branch, built, Parser.leaf, leaf]

structure Range (source : Str) (span : Span) (raw : Str) : Prop where
  length : span.start.val + raw.val.length = span.end.val
  inside : span.end.val ≤ source.val.length
  slice : (source.val.drop span.start.val).take raw.val.length = raw.val

def Checks.atom : Prop :=
  Library → FoldPremise actualFold → PowerDiagnostics.Text →
  ∀ (p next : Parser) (span : Span) (raw : Str) (whole frac : List U8),
    Bumps p next span raw →
    Token raw whole frac →
    ((41 < raw.val.length ∨ 38 < whole.length ∨ 38 < frac.length) →
      Rejected p next span (toStr "INVALID_VALUE") (toStr "")) ∧
    (raw.val.length ≤ 41 → whole.length ≤ 38 → frac.length ≤ 38 → ¬ Fits 38 (meaning whole frac) →
      Rejected p next span (toStr "NUMBER_OVERFLOW") (toStr "DMN-1.6/numeric-semantics")) ∧
    (Admitted raw whole frac →
      ∃ n, p.atom = .ok (.Ok (leaf span n), next) ∧
        Holds (RestatementView.stored n) (meaning whole frac) ∧
        (Feelite.RestatementView.stored n).2 = .Ok ())

theorem atom : Checks.atom := by
  intro lib fold text p next span raw whole frac bump tok
  obtain ⟨size, widths, off, ok⟩ := decision lib fold raw whole frac tok
  refine ⟨?_, ?_, ?_⟩
  · intro invalidWidth
    apply invalid text bump
    by_cases long : 41 < raw.val.length
    · exact .inl (size long)
    · exact .inr (widths (by omega) (invalidWidth.resolve_left long))
  · intro short wh fr out
    exact outside text bump (off short wh fr out)
  · intro valid
    obtain ⟨d, read, _, _, n, built, same, domain⟩ := ok valid
    exact ⟨n, parsed bump read built, same, domain⟩

theorem atom_narrow (lib : Library) (fold : FoldPremise actualFold)
    (bump : Bumps p next span raw) (tok : Token raw whole frac)
    (valid : Admitted raw whole frac) :
    ∃ n, p.atom = .ok (.Ok (leaf span n), next) ∧
      Holds (RestatementView.stored n) (meaning whole frac) ∧
      (RestatementView.stored n).2 = .Ok () ∧ RestatementView.IsNarrow n := by
  have ok := (decision lib fold raw whole frac tok).2.2.2 valid
  obtain ⟨d, read, within, _, n, built, same, domain⟩ := ok
  have publish := NumberInputs.literalBounds d within.1 within.2
  obtain ⟨x, run, _, narrow⟩ :=
    NumberConstructionProof.literal_stores_narrow fold d within.1 publish
  have sameNumber := Result.ok_injective (run.symm.trans built)
  exact ⟨n, parsed bump read built, same, domain, sameNumber ▸ narrow⟩

theorem recover (lib : Library) (fold : FoldPremise actualFold) (text : PowerDiagnostics.Text)
    {node : Expr} (bump : Bumps p next span raw)
    (tok : Token raw whole frac) (parsed : p.atom = .ok (.Ok node, next)) :
    Admitted raw whole frac ∧ ∃ n, node = leaf span n ∧
      Holds (RestatementView.stored n) (meaning whole frac) ∧
      (Feelite.RestatementView.stored n).2 = .Ok () := by
  obtain ⟨bad, overflow, good⟩ := atom lib fold text p next span raw whole frac bump tok
  have noError : ∀ code cause, ¬ Rejected p next span code cause := by
    rintro code cause ⟨_, err⟩
    cases Result.ok_injective (parsed.symm.trans err)
  have written : raw.val.length ≤ 41 ∧ whole.length ≤ 38 ∧ frac.length ≤ 38 := by
    by_contra h
    exact noError _ _ (bad (by omega))
  obtain ⟨short, wh, fr⟩ := written
  have fits : Fits 38 (meaning whole frac) := by
    by_contra outside
    exact noError _ _ (overflow short wh fr outside)
  have admitted : Admitted raw whole frac := ⟨short, wh, fr, fits⟩
  obtain ⟨n, actual, value, status⟩ := good admitted
  cases Result.ok_injective (parsed.symm.trans actual)
  exact ⟨admitted, n, rfl, value, status⟩

end
end Feelite.ArithmeticLiteral
