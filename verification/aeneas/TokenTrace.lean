import LexerCalls
import BoundarySpec
import NumberInputs

namespace Feelite.NumericLexer

open Aeneas Aeneas.Std
open LexerExtract.«syntax».token (Lexer)
open AtomExtract.«syntax».token (CompileTokens Token TokenKind)
open NumberInputs (checked)

noncomputable section

open BoundarySpec (Span)
open alloc.vec (Vec)

def initial (source : Str) : Lexer := ⟨source, 0#usize, 1#usize, 1#usize⟩

def Tokens (source : Str) (expected : List Token) : Prop :=
  ∃ table, LexerExtract.scan source = .ok (.Ok table) ∧
    table.tokens.val = expected ∧ table.text.val = []

open LexerExtract (scan_next scan)
open feelite.diagnostic (Diagnostic)

inductive Prefix : Lexer → Vec String → List Token → Lexer → Vec String → Prop where
  | empty {l text} : Prefix l text [] l text
  | step {l m r x y z t more}
      (read : l.next x = .ok (.Ok t, m, y)) (keep : t.kind ≠ .Eof)
      (tail : Prefix m y more r z) : Prefix l x (t :: more) r z

variable {l m r : Lexer} {x y z : Vec String} {ts us : List Token} {s : Str}

theorem Prefix.append (left : Prefix l x ts m y) (right : Prefix m y us r z) :
    Prefix l x (ts ++ us) r z := by
  induction left with
  | empty => exact right
  | step read keep _ tail => exact .step read keep (tail right)

theorem consume (path : Prefix l x ts r z) (s : Str) (v : Vec Token)
    (room : v.val.length + ts.length ≤ Usize.max) :
    ∃ out : Vec Token, out.val = v.val ++ ts ∧
      scan_next s l v x = scan_next s r out z := by
  induction path generalizing v with
  | empty => exact ⟨v, by rw [List.append_nil], rfl⟩
  | @step l m r x y z t more read keep _ tail =>
    rw [List.length_cons] at room
    obtain ⟨next, pushed, joined⟩ := checked (Vec.push_spec v t (by omega))
    obtain ⟨out, vals, rest⟩ := tail next (by rw [joined, List.length_append, List.length_singleton]; omega)
    refine ⟨out, by rw [vals, joined, List.append_assoc]; rfl, ?_⟩
    rw [← rest]
    conv => lhs; unfold scan_next
    simp only [read, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, pushed]
    cases kind : t.kind <;> first | rfl | exact (keep kind).elim

theorem scanned (path : Prefix (initial s) (Vec.new String) ts l x)
    {ending : Span} (last : l.next x = .ok (.Ok ⟨.Eof, ending⟩, r, z))
    (room : ts.length < Usize.max) :
    ∃ table, scan s = .ok (.Ok table) ∧ table.tokens.val = ts ++ [⟨.Eof, ending⟩] ∧
      table.text = z := by
  obtain ⟨v, data, steps⟩ := consume path s (Vec.new Token)
    (by change 0 + ts.length ≤ _; omega)
  change v.val = ts at data
  obtain ⟨out, pushed, joined⟩ := checked
    (Vec.push_spec v (⟨.Eof, ending⟩ : Token) (by rw [data]; exact room))
  refine ⟨⟨out, z⟩, ?_, by rw [joined, data], rfl⟩
  change scan_next s (initial s) (Vec.new Token) (Vec.new String) = _
  rw [steps]
  unfold scan_next
  simp only [last, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, pushed]

theorem scanError (path : Prefix (initial s) (Vec.new String) ts l x)
    {d : Diagnostic} (last : l.next x = .ok (.Err d, r, z))
    (room : ts.length ≤ Usize.max) : scan s = .ok (.Err d) := by
  obtain ⟨_, _, steps⟩ := consume path s (Vec.new Token)
    (by change 0 + ts.length ≤ _; omega)
  change scan_next s (initial s) (Vec.new Token) (Vec.new String) = _
  rw [steps]
  unfold scan_next
  simp only [last, Std.bind_ok, Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, Std.bind_tc_ok]

theorem assembled (path : Prefix (initial s) (Vec.new String) ts l (Vec.new String))
    {ending : Span} (last : l.next (Vec.new String) = .ok (.Ok ⟨.Eof, ending⟩, l, Vec.new String))
    (room : ts.length < Usize.max) : Tokens s (ts ++ [⟨.Eof, ending⟩]) := by
  obtain ⟨table, ok, stored, state⟩ := scanned path last room
  exact ⟨table, ok, stored, by rw [state]; rfl⟩

end
end Feelite.NumericLexer
