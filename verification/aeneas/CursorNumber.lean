import CursorAdvance
import WidthSource
import RestatementView

namespace Feelite.TokenCursor

open Aeneas Aeneas.Std
open AtomExtract.«syntax».token (CompileTokens Token TokenKind)
open AtomExtract.«syntax».parser (Parser)
open NumberInputs (checked)

noncomputable section

open BoundarySpec DecimalStorage
open NumberLiteral (FoldPremise actualFold)
open ArithmeticLiteral (Library Spelled meaning Bumps Rejected Admitted leaf)
open NumericWidth (Counting Read whole fraction remaining)

variable {p : Parser} {span : Span} {raw : Str} {n : Usize} {s : Slice U8}

theorem bump (read : Lookup) (last : Ends p) (place : At p ⟨.Number raw, span⟩) :
    ∃ i : Usize, i.val = p.cursor.val + 1 ∧ i.val < p.tokens.tokens.val.length ∧
      Bumps p {p with cursor := i, leading_groups := false} span raw := by
  obtain ⟨i, run, bound, _, step⟩ := advance read p _ last place
  exact ⟨i, step (by intro h; cases h), bound, run⟩

theorem eof (read : Lookup) (last : Ends p) (place : At p ⟨.Eof, span⟩) :
    let q := {p with leading_groups := false}
    p.bump = .ok (⟨.Eof, span⟩, q) ∧ q.bump = .ok (⟨.Eof, span⟩, q) := by
  obtain ⟨_, run, _, stop, _⟩ := advance read p _ last place
  cases stop rfl
  let q := {p with leading_groups := false}
  obtain ⟨_, again, _, stopAgain, _⟩ := advance read q ⟨.Eof, span⟩ last place
  cases stopAgain rfl
  exact ⟨run, again⟩

def Consumes (p : Parser) (span : Span) (raw : Str) (xs : List U8) (n : Usize) : Prop :=
    let a := whole xs
    let b := fraction (remaining xs)
    ∃ i : Usize, i.val = p.cursor.val + 1 ∧ i.val < p.tokens.tokens.val.length ∧
      let q := {p with cursor := i, leading_groups := false}
      Bumps p q span raw ∧
      (41 < n.val ∨ 38 < a.length ∨ 38 < b.length →
        Rejected p q span (toStr "INVALID_VALUE") (toStr "")) ∧
      (n.val ≤ 41 → a.length ≤ 38 → b.length ≤ 38 → ¬ Fits 38 (meaning a b) →
        Rejected p q span (toStr "NUMBER_OVERFLOW") (toStr "DMN-1.6/numeric-semantics")) ∧
      (Admitted raw a b →
        ∃ x, p.atom = .ok (.Ok (leaf span x), q) ∧ Holds (RestatementView.stored x) (meaning a b) ∧ (Feelite.RestatementView.stored x).2 = .Ok () ∧
          RestatementView.IsNarrow x ∧
          Spelled p.source (leaf span x) (toStr "evaluate") (.ok (meaning a b)))

def Checks.number : Prop :=
  Lookup → Counting → Library → FoldPremise actualFold → PowerDiagnostics.Text →
  ∀ (p : Parser) (span : Span) (raw : Str) (s : Slice U8) (n : Usize), Ends p →
    At p ⟨.Number raw, span⟩ → Read p.source span raw s n →
    Consumes p span raw s.val n

theorem number : Checks.number := by
  intro read lib bytes fold text p span raw s n last place range
  obtain ⟨i, step, bound, run⟩ := bump read last place
  obtain ⟨src, tok⟩ := NumericWidth.range lib range
  obtain ⟨invalid, overflow, _⟩ :=
    ArithmeticLiteral.atom bytes fold text p _ span raw _ _ run tok
  have length : n.val = raw.val.length := Nat.add_left_cancel (range.stop.trans src.length.symm)
  refine ⟨i, step, bound, run, ?_, ?_, ?_⟩
  · intro bad
    exact invalid (length ▸ bad)
  · intro short
    exact overflow (length ▸ short)
  · intro valid
    obtain ⟨x, parsed, stored, published, narrow⟩ := ArithmeticLiteral.atom_narrow bytes fold run tok valid
    exact ⟨x, parsed, stored, published, narrow,
      NumericWidth.number lib range run parsed rfl le_rfl le_rfl⟩

end
end Feelite.TokenCursor
