import CursorRead

namespace Feelite.TokenCursor

open Aeneas Aeneas.Std
open AtomExtract.«syntax».token (CompileTokens Token TokenKind)
open AtomExtract.«syntax».parser (Parser)
open NumberInputs (checked)

noncomputable section

def result (p : Parser) (t : Token) (i : Usize) : Parser :=
  { p with
    cursor := i
    leading_groups := match t.kind with
      | .Open => p.leading_groups
      | _ => false
    top_context := match t.kind with
      | .OpenContext => if p.leading_groups then some t.span.start else p.top_context
      | _ => p.top_context }

theorem progress (p : Parser) (t : Token) (i : Usize) (more : t.kind ≠ .Eof)
    (run : p.cursor + 1#usize = Result.ok i) :
    p.after_current t = .ok (t, result p t i) := by
  rcases t with ⟨kind, span⟩
  cases kind
  all_goals try exact (more rfl).elim
  all_goals cases g : p.leading_groups <;>
    simp only [Parser.after_current, g, result, Std.bind_ok, run, Bool.false_eq_true,
      ite_true, ite_false, Std.uncurry_apply_pair]

theorem stay (p : Parser) (t : Token) (endOfInput : t.kind = .Eof) :
    p.after_current t = .ok (t, result p t p.cursor) := by
  rcases t with ⟨kind, span⟩
  change kind = .Eof at endOfInput
  subst kind
  cases g : p.leading_groups <;>
    simp only [Parser.after_current, g, result, Std.bind_ok, Bool.false_eq_true, ite_false, ite_true,
      Std.uncurry_apply_pair]

def Checks.advance : Prop :=
  Lookup → ∀ (p : Parser) (t : Token), Ends p → At p t →
    ∃ i, p.bump = .ok (t, result p t i) ∧ i.val < p.tokens.tokens.val.length ∧
      (t.kind = .Eof → i = p.cursor) ∧ (t.kind ≠ .Eof → i.val = p.cursor.val + 1)

theorem advance : Checks.advance := by
  intro read p t last place
  simp only [Parser.bump, current read place, Std.bind_ok]
  by_cases eof : t.kind = .Eof
  · exact ⟨p.cursor, stay p t eof, inside place, fun _ => rfl, fun h => (h eof).elim⟩
  · obtain ⟨i, run, value, bound⟩ := add last place eof
    exact ⟨i, progress p t i eof run, bound, fun h => (eof h).elim, fun _ => value⟩
end
end Feelite.TokenCursor
