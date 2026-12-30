import ReferenceCalls

namespace Feelite.DeclaredName

open Aeneas Aeneas.Std Result
open AtomExtract.«syntax».names
open AtomExtract.«syntax».parser (Parser)
open AtomExtract.«syntax».parser.entry.Parser (expression_head)
open AtomExtract.«syntax».token (Token)
open OutcomeCall.«syntax».ast (Expr)
open feelite.diagnostic (Span)

noncomputable section

private theorem call_ok {α β : Type} {e : Result α} {f : α → Result β} {y : β}
    (run : Aeneas.Std.bind e f = .ok y) : ∃ x, e = .ok x ∧ f x = .ok y := by
  cases e using Aeneas.Std.Result.cases with
  | ret x => exact ⟨x, rfl, by simpa only [Aeneas.Std.bind_ok] using run⟩
  | vis e k => simp only [Aeneas.Std.bind_vis, vis_not_ok] at run
  | div => simp only [Aeneas.Std.bind_div, div_not_ok] at run

private theorem not_blocked {p q : Result Bool}
    (h : (do let b ← p
             if b then do let b1 ← q
                          ok (¬ b1)
             else ok false : Result Bool) = .ok true) :
    p = .ok true ∧ q = .ok false := by
  obtain ⟨a, ha, okA⟩ := call_ok h
  cases a
  · exact False.elim (Bool.false_ne_true (Result.ok_injective okA))
  obtain ⟨b, hb, okB⟩ := call_ok okA
  cases b
  · exact ⟨ha, hb⟩
  exact False.elim (Bool.false_ne_true (Result.ok_injective okB))

private theorem next_if_false {p q : Result Bool} :
    (do let b ← p
        if b then ok true else q : Result Bool) = .ok false ↔
      p = .ok false ∧ q = .ok false := by
  constructor
  · intro h
    obtain ⟨a, ha, run⟩ := call_ok h
    cases a
    · exact ⟨ha, run⟩
    exact False.elim (Bool.false_ne_true (Result.ok_injective run).symm)
  · rintro ⟨rfl, rfl⟩
    simp only [Aeneas.Std.bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem declaration {raw : Str} (valid : valid_declaration_name raw = .ok true) :
    identifier raw = .ok true ∧ keyword raw = .ok false ∧ reference_name raw = .ok none := by
  unfold valid_declaration_name at valid
  obtain ⟨id, right⟩ := not_blocked valid
  unfold reserved_definition at right
  obtain ⟨kw, plain⟩ := next_if_false.mp right
  refine ⟨id, kw, ?_⟩
  obtain ⟨o, called, result⟩ := call_ok plain
  cases o
  · exact called
  · exact False.elim (Bool.false_ne_true (Result.ok_injective result).symm)

abbrev wordEq := AtomExtract.Str.Insts.CoreCmpPartialEqStr.eq

theorem nonkeyword {raw : Str} (kw : keyword raw = .ok false) :
    wordEq raw (toStr "if") = .ok false ∧
    wordEq raw (toStr "function") = .ok false ∧
    wordEq raw (toStr "for") = .ok false ∧
    wordEq raw (toStr "some") = .ok false ∧
    wordEq raw (toStr "every") = .ok false := by
  simp only [keyword, next_if_false] at kw
  unfold wordEq
  grind only

def Separator (boundary : Token) : Prop :=
  match boundary.kind with
  | .Operator _ | .Eof => True
  | _ => False

theorem reference {raw : Str} (plain : reference_name raw = .ok none)
    {p : Parser} (owner : p.expression_stop = none)
    {tok : Token} (current : p.current = .ok tok) (follow : Separator tok) (span : Span) :
    p.prepare_reference raw span = p.resolve_plain_reference raw span false := by
  simp only [Parser.prepare_reference, plain, current, owner,
    AtomExtract.core.option.Option.and_then, Aeneas.Std.bind_ok]
  unfold Separator at follow
  cases found : tok.kind <;> first | rfl | rw [found] at follow; exact False.elim follow

theorem head {raw : Str} (valid : valid_declaration_name raw = .ok true)
    {span : Span} {p q : Parser}
    (current : p.current = .ok ⟨.Word raw, span⟩)
    (advance : p.bump = .ok (⟨.Word raw, span⟩, q))
    {tok : Token} (next : q.current = .ok tok) (follow : Separator tok)
    (owner : q.expression_stop = none) {e : Expr}
    (resolved : q.resolve_plain_reference raw span false = .ok (.Ok (.Finished e), q)) :
    expression_head p = .ok (.Ok (.Ready e), q) := by
  obtain ⟨_, kw, plain⟩ := declaration valid
  obtain ⟨cond, fn, loopFor, someWord, every⟩ := nonkeyword kw
  have read := (reference plain owner next follow span).trans resolved
  unfold wordEq at cond fn loopFor someWord every
  simp only [expression_head, current, AtomExtract.«syntax».parser.primary_exclusion,
    Aeneas.Std.bind_ok, cond, fn, loopFor, someWord, every, kw, massert,
    Bool.false_eq_true, not_false_eq_true, ↓reduceIte, advance, Aeneas.Std.uncurry_apply_pair, read,
    core.result.Result.Insts.CoreOpsTry.branch]

end
end Feelite.DeclaredName
