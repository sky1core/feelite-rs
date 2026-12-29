import LexerNumber

namespace Feelite.NumericLexer

open Aeneas Aeneas.Std
open LexerExtract.«syntax».token (Lexer)
open AtomExtract.«syntax».token (CompileTokens Token TokenKind)
open NumericWidth (ascii Counting whole remaining fraction spelling)
open NumberInputs (checked)

noncomputable section

open LexerExtract.core.str.Str (starts_with)

def NoBom (xs : List U8) : Prop :=
  ¬ List.IsPrefix [239, 187, 191] (xs.map (fun b => b.val))

def Plain (xs : List U8) : Prop :=
  NoBom xs ∧ ∀ b, xs[0]? = some b → 32 < b.val ∧ b.val ≠ 47

structure Leading : Prop where
  first : ∀ s : Slice U8, LexerExtract.core.slice.Slice.first s = .ok s.val[0]?
  bom : ∀ s : Str, Valid s.val → NoBom s.val →
    starts_with s (Char.ofNat 65279) = .ok false
  comment : ∀ (s p : Str), Valid s.val → (∀ b, s.val[0]? = some b → b.val ≠ 47) →
    (∃ b, p.val[0]? = some b ∧ b.val = 47) → starts_with s p = .ok false
  endOfInput : ∀ s : Str, s.val = [] →
    ∃ it, core.str.iter.IteratorChars.next ⟨⟨s, 0⟩⟩ = .ok (none, it)

theorem noTrivia (lib : Library) (leading : Leading)
    (l : Lexer) (rest : Str) (cut : suffix l.source l.offset = .ok rest)
    (valid : Valid rest.val) (plain : Plain rest.val) :
    l.skip_trivia = .ok (.Ok (), l) := by
  have bytesOk := lib.asBytes rest valid
  have bom := leading.bom rest valid plain.1
  have noSlash := fun b h => (plain.2 b h).2
  have block := leading.comment rest (toStr "/*") valid noSlash ⟨47#u8, by decide +kernel, rfl⟩
  have line := leading.comment rest (toStr "//") valid noSlash ⟨47#u8, by decide +kernel, rfl⟩
  unfold suffix fromIndex at cut
  unfold bytes at bytesOk
  rw [Lexer.skip_trivia, cut, Std.bind_ok, bytesOk, Std.bind_ok,
    leading.first, Std.bind_ok]
  cases front : rest.val[0]? with
  | none =>
    by_cases zero : l.offset = 0#usize <;>
      simp [zero, bom, block, line, massert]
  | some b =>
    have hi := (plain.2 b front).1
    have space : b ≠ 32#u8 := by rw [ne_eq, UScalar.eq_equiv]; change b.val ≠ 32; omega
    have above : ¬ b ≤ 13#u8 := by change ¬ b.val ≤ 13; omega
    by_cases zero : l.offset = 0#usize <;>
      simp [zero, bom, block, line, massert, above] <;> split <;> first | rfl | contradiction

theorem eof (lib : Library) (leading : Leading) (l : Lexer) (text : alloc.vec.Vec String)
    (last : l.offset.val = l.source.val.length) (valid : Valid l.source.val) :
    l.next text = .ok (.Ok ⟨.Eof, mark l l.offset⟩, l, text) := by
  have boundary : Boundary l.source.val l.offset.val := by
    rw [last]
    exact ⟨le_rfl, by simpa using valid, by simp only [List.drop_length]; exact ⟨[], rfl⟩⟩
  obtain ⟨rest, cut, eq⟩ := lib.right l.source l.offset boundary
  have empty : rest.val = [] := by rw [eq, last, List.drop_length]
  have tail : Valid rest.val := by rw [empty]; exact ⟨[], rfl⟩
  have skip := noTrivia lib leading l rest cut tail (by simp [Plain, NoBom, empty])
  have word := nameStop lib rest true tail (by simp [empty])
  obtain ⟨it, noChar⟩ := leading.endOfInput rest empty
  obtain ⟨v, add, value⟩ := checked (UScalar.add_spec (x := l.offset) (y := 0#usize)
    (by rw [UScalar.max_USize_eq]; change l.offset.val + 0 ≤ Usize.max; rw [last, Nat.add_zero]; exact l.source.property))
  have same : v = l.offset := (UScalar.eq_equiv ..).mpr (by simpa using value)
  subst v
  unfold suffix fromIndex at cut
  simp only [Lexer.next, skip, Std.bind_ok, Std.uncurry_apply_pair,
    core.result.Result.Insts.CoreOpsTry.branch, cut, word, bne_self_eq_false,
    Bool.false_eq_true, ite_false, core.str.Str.chars, noChar,
    Lexer.span, add, mark]
end
end Feelite.NumericLexer
