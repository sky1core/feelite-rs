import LexerStep
import WidthMaximum

namespace Feelite.NumericLexer

open Aeneas Aeneas.Std
open LexerExtract.«syntax».token (Lexer exponent_width)
open LexerExtract.«syntax».names (name_prefix_len name_prefix_len_loop ascii_name_char)
open NumericWidth (ascii Counting remaining whole fraction spelling)
open AtomExtract.«syntax».token (Token TokenKind)

noncomputable section

open NumericWidth (Candidate Read)
open NumberInputs (checked)

theorem digits (xs : List U8) (b : U8) (h : b ∈ spelling xs) :
    46 ≤ b.val ∧ b.val ≤ 57 := by
  have wholeOk := NumericWidth.numerals xs
  have fracOk := NumericWidth.fractional (remaining xs)
  unfold spelling ArithmeticLiteral.written at h
  rw [List.mem_append] at h
  rcases h with h | h
  · have := wholeOk b h
    omega
  · split at h
    · cases h
    · rcases List.mem_cons.mp h with eq | tail
      · subst b
        decide
      · have := fracOk b tail
        omega

theorem atNumber (xs : List U8) (start : ∃ k, Candidate xs k) :
    Ascii (spelling xs) ∧ ∃ b, xs[0]? = some b ∧ 46 ≤ b.val ∧ b.val ≤ 57 := by
  refine ⟨fun b h => Nat.lt_of_le_of_lt (digits xs b h).2 (by decide), ?_⟩
  obtain ⟨k, left⟩ := start
  obtain ⟨pos, le⟩ := NumericWidth.candidate left
  obtain ⟨tail, eq⟩ := NumericWidth.piece xs
  cases h : spelling xs with
  | nil => simp [h] at le; omega
  | cons b bs =>
    have bounds := digits xs b (by simp [h])
    rw [h] at eq
    exact ⟨b, by rw [← eq]; rfl, bounds⟩

def restOf (l : Lexer) := l.source.val.drop l.offset.val

structure Ready (l : Lexer) : Prop where
  start : Boundary l.source.val l.offset.val
  room : l.source.val.length < Usize.max
  column : l.column.val ≤ l.offset.val + 1
  number : ∃ k, Candidate (restOf l) k
  follow : Follower ((restOf l).drop (spelling (restOf l)).length)

def Checks.next : Prop :=
  Library → Counting → ∀ (before l : Lexer) (text : alloc.vec.Vec String),
    before.skip_trivia = .ok (.Ok (), l) → Ready l →
    ∃ rest raw n stop col,
      before.next text = .ok (.Ok ⟨.Number raw, mark l stop⟩, move l stop col, text) ∧
      Read l.source (mark l stop) raw rest n ∧
      raw.val = spelling (restOf l) ∧ n.val = (spelling (restOf l)).length ∧
      col.val = l.column.val + n.val ∧ stop.val ≤ l.source.val.length ∧
      col.val ≤ stop.val + 1 ∧ Boundary l.source.val stop.val

theorem next : Checks.next := by
  intro lib counts before l text skip ready
  obtain ⟨rest, start, h⟩ := lib.right _ _ ready.start
  have valid : Valid rest.val := h.symm ▸ ready.start.2.2
  obtain ⟨n, run, len⟩ := NumericWidth.matched counts rest
  have hd : rest.val = restOf l := h
  have number : ∃ k, Candidate rest.val k := hd.symm ▸ ready.number
  have positive : 0 < n.val := by
    obtain ⟨k, left⟩ := number
    obtain ⟨pos, le⟩ := NumericWidth.candidate left
    exact len.symm ▸ pos.trans_le le
  obtain ⟨small, b, head, low, high⟩ := atNumber _ number
  have inside : n.val ≤ rest.val.length := len.trans_le (NumericWidth.piece rest.val).length_le
  have portion : rest.val.take n.val = spelling rest.val := by
    rw [len]
    exact (List.prefix_iff_eq_take.mp (NumericWidth.piece _)).symm
  have boundary := cut valid inside (by rw [portion]; exact small)
  obtain ⟨tail, after, tv⟩ := lib.right rest n boundary
  obtain ⟨raw, read, rv⟩ := lib.left rest n boundary
  have endOk : Valid tail.val := tv.symm ▸ boundary.2.2
  have follow : Follower tail.val := by rw [tv, len, hd]; exact ready.follow
  have asciiRaw : Ascii raw.val := by rw [rv, portion]; exact small
  have length : raw.val.length = n.val := by rw [rv, portion, len]
  have within : l.offset.val + n.val ≤ l.source.val.length := by
    have := ready.start.1
    rw [h, List.length_drop] at inside
    omega
  have room := ready.room
  have column := ready.column
  obtain ⟨stop, off, stopEq⟩ := checked (UScalar.add_spec (x := l.offset) (y := n)
    (by rw [UScalar.max_USize_eq]; omega))
  obtain ⟨col, inc, colEq⟩ := checked (UScalar.add_spec (x := l.column) (y := n)
    (by rw [UScalar.max_USize_eq]; omega))
  have runNext := step lib before l text rest tail raw n stop col b skip start valid head
    low high run positive after endOk follow read asciiRaw length off inc
  refine ⟨rest, raw, n, stop, col, runNext, ⟨h, run, positive, stopEq.symm, rv⟩,
    by rw [rv, portion, hd], by rw [len, hd], colEq, by omega, by omega, ?_⟩
  rw [stopEq]
  refine ⟨within, ?_, ?_⟩
  · obtain ⟨a, first⟩ := ready.start.2.1
    obtain ⟨z, mid⟩ := boundary.2.1
    rw [h] at mid
    refine ⟨a ++ z, ?_⟩
    have eq := List.take_append_drop l.offset.val (l.source.val.take (l.offset.val + n.val))
    rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, Nat.add_sub_cancel_left] at eq
    rw [← eq, List.map_append, first, mid]
    simp [Identifier.encoded]
  · rw [← List.drop_drop, ← h]
    exact boundary.2.2

end
end Feelite.NumericLexer
