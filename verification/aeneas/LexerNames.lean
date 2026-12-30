import LexerInput

namespace Feelite.NumericLexer

open Aeneas Aeneas.Std
open LexerExtract.«syntax».token (Lexer exponent_width)
open LexerExtract.«syntax».names (name_prefix_len name_prefix_len_loop ascii_name_char)
open NumericWidth (ascii Counting remaining whole fraction spelling)
open AtomExtract.«syntax».token (Token TokenKind)

noncomputable section

def Separator (b : U8) (initial : Bool) : Prop :=
  b.val < 128 ∧ (b.val < 65 ∨ 90 < b.val) ∧ b.val ≠ 95 ∧
    (b.val < 97 ∨ 122 < b.val) ∧ (initial = true ∨ b.val < 48 ∨ 57 < b.val)

def Follower (xs : List U8) := ∀ b, xs[0]? = some b → Separator b false

theorem noExponent (lib : Library) (s : Str) (valid : Valid s.val) (sep : Follower s.val) :
    exponent_width s = .ok none := by
  have none := lib.strip s valid (by
    intro b h
    have small := sep b h
    unfold Separator at small
    omega)
  rw [exponent_width, none, Std.bind_ok]
  have branch := lib.noneBranch
  unfold tryOption at branch
  rw [branch, Std.bind_ok]
  exact lib.noneReturn

theorem other (b : U8) (initial : Bool) (sep : Separator b initial) :
    ascii_name_char b initial = .ok false := by
  obtain ⟨_, upper, under, lower, last⟩ := sep
  have alpha : LexerExtract.core.num.U8.is_ascii_alphabetic b = .ok false := by
    unfold LexerExtract.core.num.U8.is_ascii_alphabetic
    have caps (ge : b ≥ 65#u8) : ¬b ≤ 90#u8 := by
      change 65 ≤ b.val at ge
      change ¬b.val ≤ 90
      omega
    have small (ge : b ≥ 97#u8) : ¬b ≤ 122#u8 := by
      change 97 ≤ b.val at ge
      change ¬b.val ≤ 122
      omega
    by_cases low : b ≥ 65#u8
    · rw [ite_eq_left low, ite_eq_right (caps low)]
      split
      next ge => simp only [small ge, decide_false, bne_self_eq_false]
      · rfl
    · have below : ¬ b ≥ 97#u8 := by change ¬ 65 ≤ b.val at low; change ¬ 97 ≤ b.val; omega
      rw [ite_eq_right low, ite_eq_right below]
  have letter : b ≠ 95#u8 := by rw [ne_eq, UScalar.eq_equiv]; exact under
  simp only [ascii_name_char, alpha, Std.bind_ok, Bool.false_eq_true, ite_false, letter]
  split
  · rfl
  next h =>
    have outside := last.resolve_left h
    have nonDigit : ¬ (48 ≤ b.val ∧ b.val ≤ 57) := by omega
    rw [NumericWidth.ascii_eq]
    simp [ascii, nonDigit]

theorem nameStop (lib : Library) (s : Str) (initial : Bool) (valid : Valid s.val)
    (head : ∀ b, s.val[0]? = some b → Separator b initial) :
    name_prefix_len s initial = .ok 0#usize := by
  have run : name_prefix_len_loop.body s initial 0#usize = .ok (.done 0#usize) := by
    have raw := lib.asBytes s valid
    unfold bytes at raw
    rw [name_prefix_len_loop.body, raw, Std.bind_ok, atIndex, Std.bind_ok]
    rw [show (0#usize).val = 0 from rfl]
    cases h : s.val[0]? with
    | none => rfl
    | some b =>
      have sep := head b h
      have small := sep.1
      have asciiByte : LexerExtract.core.num.U8.is_ascii b = .ok true := by
        have below : b ≤ 127#u8 := by change b.val ≤ 127; omega
        simp [LexerExtract.core.num.U8.is_ascii, below]
      have test := other b initial sep
      cases initial <;> simp only [Bool.false_eq_true, ite_false, ite_true, decide_true,
        Std.bind_ok, asciiByte, test]
  rw [name_prefix_len, name_prefix_len_loop, loop.eq_1]
  simp only [run, Std.bind_ok]

end
end Feelite.NumericLexer
