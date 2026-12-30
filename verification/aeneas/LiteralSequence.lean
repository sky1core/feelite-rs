import LiteralDigit
import LiteralFinish

namespace Feelite.ArithmeticLiteral

open Aeneas Aeneas.Std
open LiteralExtract.number.literal (digits)
open NumberConstructionSpec (literalValue)
open NumberLiteral (FoldPremise actualFold)
open BoundarySpec DecimalStorage

noncomputable section

def Numerals (xs : List U8) : Prop := ∀ b ∈ xs, 48 ≤ b.val ∧ b.val ≤ 57

def values (xs : List U8) : List ℕ := xs.map (fun b => b.val - 48)

def written (whole frac : List U8) : List U8 :=
  whole ++ (if frac = [] then [] else 46#u8 :: frac)

structure Token (raw : Str) (whole frac : List U8) : Prop where
  bytes : raw.val = written whole frac
  wholeDigits : Numerals whole
  fractionDigits : Numerals frac
  nonempty : 0 < whole.length + frac.length

def meaning (whole frac : List U8) : ℚ :=
  decimal (coefficient (values whole ++ values frac)) frac.length

variable {s : Scan} {it : Iter} {i f : ℕ} {xs tail : List U8} {prev : List ℕ}

theorem sequence (lib : Library) (dot first : Bool)
    (state : Scanned s i f (coefficient prev))
    (valid : Numerals xs) (room : i + f + xs.length ≤ 41)
    (stream : Reads (xs ++ tail) it) :
    ∃ t : Scan, ∃ rest after, Reads tail rest ∧
      Scanned t (if dot then i else i + xs.length) (if dot then f + xs.length else f)
        (coefficient (prev ++ values xs)) ∧
      s.read it first dot = t.read rest after dot := by
  induction xs generalizing first s it i f prev with
  | nil => exact ⟨s, it, first, stream, by simpa [values] using state, rfl⟩
  | cons b bs ih =>
    obtain ⟨lo, hi⟩ := valid b (List.mem_cons_self)
    have restValid : Numerals bs := fun x hx => valid x (List.mem_cons_of_mem _ hx)
    rw [List.length_cons] at room
    cases stream with
    | @cons _ mid _ _ read more =>
      obtain ⟨t, next, run⟩ := digit lib first dot state lo hi (by omega) read
      rw [← appended] at next
      obtain ⟨u, lastIt, nextFirst, lastRead, facts, after⟩ :=
        ih false next restValid (by cases dot <;> simp <;> omega) more
      refine ⟨u, lastIt, nextFirst, lastRead, ?_, run.trans after⟩
      cases dot <;> simpa [values, List.append_assoc, Nat.add_assoc, Nat.add_comm 1] using facts

variable {raw : Str} {whole frac : List U8}

theorem Token.size (tok : Token raw whole frac) (bytes : raw.val.length ≤ 41) :
    whole.length + frac.length ≤ 41 := by
  rw [tok.bytes, written] at bytes
  split at bytes
  next empty => simp [empty] at bytes ⊢; exact bytes
  next => simp only [List.length_append, List.length_cons] at bytes; omega

theorem consume (lib : Library) (tok : Token raw whole frac) (bytes : raw.val.length ≤ 41) :
    ∃ s : Scan, Scanned s whole.length frac.length (coefficient (values whole ++ values frac)) ∧
      digits raw .Bare = s.result := by
  obtain ⟨it, read, run⟩ := (width lib raw).2 bytes
  have size := tok.size bytes
  rw [tok.bytes, written] at read
  have init : Scanned empty 0 0 (coefficient []) := start
  obtain ⟨s, mid, first, more, state, left⟩ := sequence lib false true init tok.wholeDigits
    (by omega) read
  simp only [Bool.false_eq_true, ite_false, Nat.zero_add, List.nil_append] at state
  split at more
  next none =>
    subst frac
    cases more with
    | nil out =>
      have nonempty := tok.nonempty
      simp at nonempty
      refine ⟨s, by simpa [values] using state, ?_⟩
      rw [run, left, last first false state (by simpa using nonempty) out]
  next someDigits =>
    cases more with
    | @cons _ tailIt _ _ period tail =>
      have onlyDigits : Reads (frac ++ []) tailIt := by simpa using tail
      obtain ⟨t, final, after, eof, complete, right⟩ :=
        sequence lib true false state tok.fractionDigits (by omega) onlyDigits
      simp only [ite_true, Nat.zero_add] at complete
      cases eof with
      | nil out =>
        have nonempty := List.length_pos_iff.mpr someDigits
        exact ⟨t, complete, run.trans (left.trans ((point lib s first period).trans
          (right.trans (last after true complete nonempty out))))⟩

end
end Feelite.ArithmeticLiteral
