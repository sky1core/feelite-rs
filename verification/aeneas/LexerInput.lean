import LexerCalls
import Identifier
import WidthSpelling

namespace Feelite.NumericLexer

open Aeneas Aeneas.Std
open LexerExtract.«syntax».token (Lexer exponent_width)
open LexerExtract.«syntax».names (name_prefix_len name_prefix_len_loop ascii_name_char)
open NumericWidth (ascii Counting remaining whole fraction spelling)
open AtomExtract.«syntax».token (Token TokenKind)

noncomputable section

abbrev fromIndex :=
  LexerExtract.core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr

abbrev toIndex :=
  LexerExtract.core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexStrStr

abbrev suffix (s : Str) (i : Usize) :=
  LexerExtract.Str.Insts.CoreOpsIndexIndex.index fromIndex s ⟨i⟩

abbrev prefixOf (s : Str) (i : Usize) :=
  LexerExtract.Str.Insts.CoreOpsIndexIndex.index toIndex s ⟨i⟩

abbrev bytes := LexerExtract.core.str.Str.as_bytes

abbrev count := LexerExtract.core.str.iter.Chars.Insts.CoreIterTraitsIteratorIteratorChar.count

abbrev tryOption := @LexerExtract.core.option.Option.Insts.CoreOpsTry_traitTry.branch

abbrev residual :=
  LexerExtract.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual

open Identifier (encoded)
open private firstByte get from Identifier

def Valid (xs : List U8) : Prop :=
  ∃ cs, xs.map (fun b => b.val) = encoded cs

def Ascii (xs : List U8) : Prop :=
  ∀ b ∈ xs, b.val < 128

def Boundary (xs : List U8) (n : ℕ) : Prop :=
  n ≤ xs.length ∧ Valid (xs.take n) ∧ Valid (xs.drop n)

structure Library : Prop where
  asBytes : ∀ s : Str, Valid s.val → bytes s = .ok (show Slice U8 from s)
  left : ∀ (s : Str) (n : Usize), Boundary s.val n.val →
    ∃ t, prefixOf s n = .ok t ∧ t.val = s.val.take n.val
  right : ∀ (s : Str) (n : Usize), Boundary s.val n.val →
    ∃ t, suffix s n = .ok t ∧ t.val = s.val.drop n.val
  first : ∀ (s : Str) (b : U8), Valid s.val → s.val[0]? = some b → b.val < 128 →
    ∃ c it, core.str.iter.IteratorChars.next ⟨⟨s, 0⟩⟩ = .ok (some c, it) ∧ c.toNat = b.val
  asciiChar : ∀ c : Char, c.toNat < 128 → LexerExtract.core.char.methods.Char.is_ascii c = .ok true
  size : ∀ c : Char, c.toNat < 128 → LexerExtract.core.char.methods.Char.len_utf8 c = .ok 1#usize
  asciiCount : ∀ s : Str, Ascii s.val →
    ∃ n, count ⟨⟨s, 0⟩⟩ = .ok n ∧ n.val = s.val.length
  strip : ∀ s : Str, Valid s.val →
    (∀ b, s.val[0]? = some b → b.val ≠ 101 ∧ b.val ≠ 69) →
    LexerExtract.core.str.Str.strip_prefix s (Array.make 2#usize ['e', 'E']) = .ok none
  noneBranch : tryOption (none : Option Str) = .ok (.Break none)
  noneReturn : residual Usize none = .ok none

theorem cut {xs : List U8} {n : ℕ} (valid : Valid xs) (le : n ≤ xs.length)
    (small : Ascii (xs.take n)) : Boundary xs n := by
  refine ⟨le, ?_⟩
  obtain ⟨cs, same⟩ := valid
  clear le
  induction n generalizing xs cs with
  | zero => exact ⟨⟨[], rfl⟩, cs, same⟩
  | succ n ih =>
    cases xs with
    | nil => exact ⟨⟨[], rfl⟩, [], rfl⟩
    | cons b bs =>
      have bound := small b (by simp)
      cases cs with
      | nil => simp [encoded] at same
      | cons c cs =>
        obtain ⟨u, front, high⟩ := firstByte c cs
        have head : b.val = u := by
          rw [← same] at front
          exact Option.some.inj front
        have width := (high (.inl (head ▸ bound))).2
        have len : ((String.utf8EncodeChar c).map UInt8.toNat).length = 1 := by
          rw [List.length_map, String.length_utf8EncodeChar, width]
        have single : (String.utf8EncodeChar c).map UInt8.toNat = [b.val] := by
          rw [encoded, List.flatMap_cons] at front
          generalize (String.utf8EncodeChar c).map UInt8.toNat = chunk at front len ⊢
          match chunk with
          | [] => simp at len
          | a :: rest =>
            simp at len
            subst rest
            have eq : a = u := Option.some.inj front
            rw [eq, head]
        have output (l : List Char) : encoded (c :: l) = b.val :: encoded l := by
          rw [encoded, List.flatMap_cons, single]
          rfl
        rw [output, List.map_cons, List.cons.injEq] at same
        obtain ⟨⟨l, pre⟩, post⟩ := ih (xs := bs) (cs := cs)
          (fun d h => small d (by simp [h])) same.2
        refine ⟨⟨c :: l, ?_⟩, post⟩
        rw [List.take_succ_cons, List.map_cons, pre, output]

theorem atIndex (s : Str) (n : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) (show Slice U8 from s) n =
      .ok s.val[n.val]? :=
  get s n

end
end Feelite.NumericLexer
