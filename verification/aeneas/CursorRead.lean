import AtomCalls
import NumberInputs

namespace Feelite.TokenCursor

open Aeneas Aeneas.Std
open AtomExtract.«syntax».token (CompileTokens Token TokenKind)
open AtomExtract.«syntax».parser (Parser)
open NumberInputs (checked)

noncomputable section

def Lookup : Prop :=
  ∀ (t : CompileTokens) (i : Usize) (tok : Token),
    t.tokens.val[if i.val < t.tokens.val.length then i.val else t.tokens.val.length - 1]? = some tok →
    t.read i = .ok tok

def At (p : Parser) (tok : Token) : Prop :=
  p.tokens.tokens.val[p.cursor.val]? = some tok

def Ends (p : Parser) : Prop :=
  ∃ last, p.tokens.tokens.val.getLast? = some last ∧ last.kind = .Eof

theorem inside {p : Parser} {tok : Token} (place : At p tok) :
    p.cursor.val < p.tokens.tokens.val.length :=
  (List.getElem?_eq_some_iff.mp place).choose

theorem peek (read : Lookup) (p : Parser) (k : Usize) (tok : Token)
    (space : p.cursor.val + k.val ≤ Usize.max)
    (found : p.tokens.tokens.val[if p.cursor.val + k.val < p.tokens.tokens.val.length
        then p.cursor.val + k.val else p.tokens.tokens.val.length - 1]? = some tok) :
    p.peek k = .ok tok := by
  obtain ⟨i, run, value⟩ := checked (UScalar.add_spec (x := p.cursor) (y := k)
    (by rw [UScalar.max_USize_eq]; exact space))
  simp only [Parser.peek, run, Std.bind_ok]
  apply read
  rw [value]
  exact found

theorem current (read : Lookup) {p : Parser} {tok : Token} (place : At p tok) :
    p.current = .ok tok := by
  apply peek read p 0#usize tok
  · change p.cursor.val + 0 ≤ Usize.max
    scalar_tac
  · have first : p.cursor.val + (0#usize).val = p.cursor.val := Nat.add_zero _
    rw [first, ite_eq_left (inside place)]
    exact place

theorem room {p : Parser} {tok : Token} (last : Ends p) (place : At p tok)
    (more : tok.kind ≠ .Eof) :
    p.cursor.val + 1 < p.tokens.tokens.val.length := by
  obtain ⟨eof, h, stop⟩ := last
  have ok := inside place
  by_contra bad
  rw [List.getLast?_eq_getElem?,
    show p.tokens.tokens.val.length - 1 = p.cursor.val by omega] at h
  exact more ((congrArg Token.kind (Option.some.inj (Eq.trans (Eq.symm place) h))).trans stop)

theorem add {p : Parser} {tok : Token} (last : Ends p) (place : At p tok)
    (more : tok.kind ≠ .Eof) :
    ∃ i, p.cursor + 1#usize = Result.ok i ∧ i.val = p.cursor.val + 1 ∧
      i.val < p.tokens.tokens.val.length := by
  have bound := room last place more
  have cap : p.tokens.tokens.val.length ≤ Usize.max := p.tokens.tokens.property
  obtain ⟨i, run, value⟩ := checked (UScalar.add_spec (x := p.cursor) (y := 1#usize)
    (by rw [UScalar.max_USize_eq]; exact bound.le.trans cap))
  exact ⟨i, run, value, value.trans_lt bound⟩
end
end Feelite.TokenCursor
