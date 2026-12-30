import WidthMaximum
import LiteralSpelling

namespace Feelite.NumericWidth

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage
open ArithmeticLiteral (Token Range Spelled Bumps meaning)
open WidthExtract.«syntax».token (numeric_width)
open AtomExtract.«syntax».parser (Parser)
open OutcomeCall.«syntax».ast (Expr)

noncomputable section

variable {source raw : Str} {span : Span} {s : Slice U8} {n : Usize}

theorem range (lib : Counting) (read : Read source span raw s n) :
    Range source span raw ∧ Token raw (whole s.val) (fraction (remaining s.val)) := by
  obtain ⟨w, run, inside, _, _, _, valid⟩ := maximum lib s
  cases Result.ok_injective (read.run.symm.trans run)
  have len : raw.val.length = n.val := by rw [read.slice, List.length_take, Nat.min_eq_left inside]
  refine ⟨⟨by rw [len, read.stop], ?_, ?_⟩, valid _ read.positive read.slice⟩
  · rw [read.start, List.length_drop] at inside
    have pos := read.positive
    have stop := read.stop
    omega
  · rw [← read.start, len, ← read.slice]

theorem number (lib : Counting) {p next : Parser} {e node : Expr}
    (read : Read source span raw s n) (bump : Bumps p next span raw)
    (parsed : p.atom = .ok (.Ok node, next)) (kind : e.kind = node.kind)
    (first : e.span.start.val ≤ span.start.val) (last : span.end.val ≤ e.span.end.val) :
    Spelled source e (toStr "evaluate") (.ok (meaning (whole s.val) (fraction (remaining s.val)))) := by
  obtain ⟨piece, tok⟩ := range lib read
  exact .number bump piece tok parsed kind first last

end
end Feelite.NumericWidth
