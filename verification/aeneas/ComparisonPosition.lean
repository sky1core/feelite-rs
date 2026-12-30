import LexerStart
import TokenTrace
import IdentifierProduct
import ComparedSource
import ComparisonInput

namespace Feelite.ComparisonLexer

open Aeneas Aeneas.Std
open NumericLexer (mark move restOf Valid Boundary suffix prefixOf Plain Library Leading)
open LexerExtract.«syntax».token (Lexer)
open AtomExtract.«syntax».token (Token TokenKind)
open BinaryExtract.eval (OrderedComparison)
open NumericDispatch (label token)
open Identifier (Unicode encoded)
open NumberInputs (checked)
open alloc.vec (Vec)
open feelite.diagnostic (Span)

noncomputable section

open ComparisonCompile (Within)
open ComparisonParser (Fits)
open NumericLexer (initial)

variable {s : Str} {l : Lexer} {xs ys : List U8} {stop col : Usize}

structure Position (s : Str) (l : Lexer) (xs : List U8) : Prop where
  source : l.source = s
  rest : restOf l = xs
  boundary : Boundary s.val l.offset.val
  row : l.line = 1#usize
  column : l.column.val ≤ l.offset.val + 1

theorem capacity (size : Within s) :
    s.val.length + 1 ≤ Usize.max ∧ s.val.length ≤ U32.max := by
  obtain ⟨limit, run, fit⟩ := ComparisonCompile.source_room
  have room := (size _ run).trans fit
  constructor
  · apply Nat.le_trans (Nat.add_le_add_right room 1)
    scalar_tac
  · apply room.trans
    rw [U32.max_eq]
    decide

theorem valid_append (left : Valid xs) (right : Valid ys) : Valid (xs ++ ys) := by
  obtain ⟨cs, a⟩ := left
  obtain ⟨ds, b⟩ := right
  exact ⟨cs ++ ds, by simp [List.map_append, a, b, encoded]⟩

theorem start (valid : Valid s.val) : Position s (initial s) s.val :=
  ⟨rfl, rfl, ⟨Nat.zero_le _, ⟨[], rfl⟩, valid⟩, rfl, le_rfl⟩

theorem Position.read (pos : Position s l xs) (lib : Library) :
    ∃ rest, suffix l.source l.offset = .ok rest ∧ rest.val = xs := by
  obtain ⟨rest, run, found⟩ := lib.right l.source l.offset (by rw [pos.source]; exact pos.boundary)
  exact ⟨rest, run, found.trans pos.rest⟩

theorem Position.before (pos : Position s l xs) :
    s.val = s.val.take l.offset.val ++ xs := by
  have same := pos.rest
  rw [restOf, pos.source] at same
  rw [← same, List.take_append_drop]

theorem Position.room (pos : Position s l (xs ++ ys)) :
    l.offset.val + xs.length ≤ s.val.length := by
  have total := congrArg List.length pos.before
  have le := pos.boundary.1
  simp only [List.length_append, List.length_take] at total
  omega

structure Advanced (l : Lexer) (stop col : Usize) (size chars : ℕ) : Prop where
  off : stop.val = l.offset.val + size
  inc : col.val = l.column.val + chars

theorem Position.step (pos : Position s l (xs ++ ys)) (size : Within s)
    {n m : Usize} (width : n.val = xs.length) (fits : m.val ≤ xs.length) :
    ∃ stop col, l.offset + n = Result.ok stop ∧ l.column + m = Result.ok col ∧
      Advanced l stop col xs.length m.val := by
  have cap := (capacity size).1
  have bound := pos.room
  have column := pos.column
  obtain ⟨a, ha, va⟩ := checked (UScalar.add_spec (x := l.offset) (y := n)
    (by rw [UScalar.max_USize_eq]; omega))
  obtain ⟨b, hb, vb⟩ := checked (UScalar.add_spec (x := l.column) (y := m)
    (by rw [UScalar.max_USize_eq]; omega))
  exact ⟨a, b, ha, hb, by rw [width] at va; exact ⟨va, vb⟩⟩

theorem Position.next (pos : Position s l (xs ++ ys)) (size : Within s)
    (part : Valid xs) (tail : Valid ys)
    {chars : ℕ} (fits : chars ≤ xs.length) (step : Advanced l stop col xs.length chars) :
    Position s (move l stop col) ys ∧ Fits (mark l stop) := by
  have bound : stop.val ≤ s.val.length := step.off.trans_le pos.room
  have cap := bound.trans (capacity size).2
  have remaining : s.val.drop stop.val = ys := by
    rw [step.off, ← List.drop_drop]
    have eq := pos.rest
    rw [restOf, pos.source] at eq
    rw [eq, List.drop_left]
  have taken : s.val.take stop.val = s.val.take l.offset.val ++ xs := by
    have join : s.val.take stop.val ++ ys = (s.val.take l.offset.val ++ xs) ++ ys := by
      have all : s.val.take stop.val ++ ys = s.val := by rw [← remaining, List.take_append_drop]
      rw [all, List.append_assoc]
      exact pos.before
    exact List.append_cancel_right join
  refine ⟨⟨pos.source, ?_, ⟨bound, ?_, ?_⟩, pos.row, ?_⟩, ?_, cap⟩
  · change l.source.val.drop stop.val = ys
    rw [pos.source, remaining]
  · change Valid (s.val.take stop.val)
    rw [taken]
    exact valid_append pos.boundary.2.1 part
  · change Valid (s.val.drop stop.val)
    rw [remaining]
    exact tail
  · change col.val ≤ stop.val + 1
    rw [step.inc, step.off]
    have := pos.column
    omega
  · change l.offset.val ≤ U32.max
    rw [step.off] at cap
    omega

end
end Feelite.ComparisonLexer
