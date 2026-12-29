import LexerInput

namespace Feelite.NumericLexer

open Aeneas Aeneas.Std
open LexerExtract.«syntax».token (Lexer exponent_width)
open LexerExtract.«syntax».names (name_prefix_len name_prefix_len_loop ascii_name_char)
open NumericWidth (ascii Counting remaining whole fraction spelling)
open AtomExtract.«syntax».token (Token TokenKind)

noncomputable section

open NumericWidth (Ends Counts digitTest ascii_eq)
open ArithmeticLiteral (Reads)

abbrev ExpIter := core.iter.adapters.take_while.TakeWhile ArithmeticLiteral.Iter Unit
abbrev expOps :=
  WidthExtract.core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator
    LexerExtract.byteIterator digitTest

def startDigits (it : ArithmeticLiteral.Iter) : ExpIter := ⟨it, false, ()⟩

theorem exponentDigits {it : ArithmeticLiteral.Iter} {xs : List U8} (input : Reads xs it) :
    Ends expOps (startDigits it) (whole xs).length := by
  induction input with
  | @nil it rest out =>
    unfold ArithmeticLiteral.step at out
    refine .zero (rest := startDigits rest) ?_
    simp only [expOps, startDigits, LexerExtract.byteIterator,
      WidthExtract.core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator,
      core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next,
      Bool.false_eq_true, ite_false, out, Std.bind_ok, Std.uncurry_apply_pair]
    rfl
  | @cons it rest b bs out more ih =>
    unfold ArithmeticLiteral.step at out
    have step : expOps.next (startDigits it) =
        if ascii b then .ok (some b, startDigits rest) else .ok (none, ⟨rest, true, ()⟩) := by
      simp only [expOps, startDigits, LexerExtract.byteIterator,
        WidthExtract.core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator,
        core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next,
        Bool.false_eq_true, ite_false, out, Std.bind_ok, Std.uncurry_apply_pair, digitTest,
        WidthExtract.«syntax».token.numeric_width.predicate.Insts.CoreOpsFunctionFnMutTupleShared3Shared2U8Bool,
        WidthExtract.«syntax».token.numeric_width.predicate.Insts.CoreOpsFunctionFnMutTupleShared3Shared2U8Bool.call_mut,
        ascii_eq]
      rfl
    unfold whole
    by_cases digit : ascii b = true
    · rw [List.takeWhile_cons_of_pos digit, List.length_cons]
      exact .more (b := b) (by rw [step, ite_eq_left digit]) ih
    · rw [List.takeWhile_cons_of_neg digit, List.length_nil]
      exact .zero (rest := ⟨rest, true, ()⟩) (by rw [step, ite_eq_right digit])

theorem scanned (lib : ArithmeticLiteral.Library) (cnt : Counts expOps) (s : Str) :
    ∃ it n, ArithmeticLiteral.Bytes s = .ok it ∧
      WidthExtract.core.iter.traits.iterator.Iterator.count.default expOps (startDigits it) = .ok n ∧
      n.val = (whole s.val).length := by
  obtain ⟨it, run, feed⟩ := lib.bytes s
  have le := (List.takeWhile_prefix (l := s.val) ascii).length_le.trans s.property
  obtain ⟨n, done, len⟩ := cnt _ _ (exponentDigits feed) le
  exact ⟨it, n, run, done, len⟩

end
end Feelite.NumericLexer
