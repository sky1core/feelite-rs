import LiteralPrefix

namespace Feelite.ArithmeticLiteral

open Aeneas Aeneas.Std Result ControlFlow
open DecimalStorage
open PublicClassificationSpecIndependent (valueOf)
open NumberInputs (checked)
open LiteralExtract.number.literal (digits digits_loop check_input_width TextStyle LiteralFailure
  DECIMAL_DIGITS MAX_DECIMAL_INPUT_BYTES)
open feelite.number.literal (DecimalDigits)

noncomputable section

abbrev Iter := LiteralExtract.core.str.iter.Bytes
abbrev step := LiteralExtract.core.str.iter.Bytes.Insts.CoreIterTraitsIteratorIteratorU8.next
abbrev compare := LiteralExtract.core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqU8
abbrev Bytes := LiteralExtract.core.str.Str.bytes
abbrev Len := LiteralExtract.core.str.Str.len
abbrev Output := core.result.Result DecimalDigits LiteralFailure

inductive Reads : List U8 → Iter → Prop where
  | nil {it rest : Iter} (out : step it = .ok (none, rest)) : Reads [] it
  | cons {it rest : Iter} {x : U8} {xs : List U8}
      (out : step it = .ok (some x, rest)) (more : Reads xs rest) : Reads (x :: xs) it

structure Library : Prop where
  length : ∀ input : Str, ∃ n, Len input = .ok n ∧ n.val = input.val.length
  bytes : ∀ input : Str, ∃ it, Bytes input = .ok it ∧ Reads input.val it
  present : ∀ b : U8, compare (some b) none = .ok false

structure Scan where
  buf : Buffer
  whole : Usize
  frac : Usize
  count : Usize
  excess : Bool

def Scan.read (s : Scan) (it : Iter) (first point : Bool) : Result Output :=
  digits_loop it s.buf false first point s.whole s.frac s.count s.excess

structure Scanned (s : Scan) (i f m : ℕ) : Prop where
  left : s.whole.val = i
  right : s.frac.val = f
  bound : s.count.val ≤ i + f
  digits : Captured s.buf s.count.val s.excess m

abbrev empty : Scan := ⟨Array.repeat 38#usize 0#u8, 0#usize, 0#usize, 0#usize, false⟩

theorem start : Scanned empty 0 0 0 :=
  ⟨rfl, rfl, Nat.le_refl 0, initial _⟩

theorem width (lib : Library) (input : Str) :
    (41 < input.val.length → digits input .Bare = .ok (.Err .TooLong)) ∧
    (input.val.length ≤ 41 → ∃ it, Reads input.val it ∧
      digits input .Bare = empty.read it true false) := by
  obtain ⟨n, len, size⟩ := lib.length input
  have gt : n > MAX_DECIMAL_INPUT_BYTES ↔ 41 < input.val.length := by
    unfold MAX_DECIMAL_INPUT_BYTES
    change 41 < n.val ↔ _
    rw [size]
  unfold Len at len
  constructor
  · intro large
    simp only [digits, check_input_width, len, Std.bind_ok, ite_eq_left (gt.mpr large),
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
  · intro small
    obtain ⟨it, run, feed⟩ := lib.bytes input
    unfold Bytes at run
    refine ⟨it, feed, ?_⟩
    have within : ¬ n > MAX_DECIMAL_INPUT_BYTES := mt gt.mp (by omega)
    simp only [digits, check_input_width, len, Std.bind_ok, ite_eq_right within,
      core.result.Result.Insts.CoreOpsTry.branch, run, Scan.read]

def Scan.nextArgs (s : Scan) (it : Iter) (first point : Bool) :=
  (it, s.buf, false, first, point, s.whole, s.frac, s.count, s.excess)

def Scan.body (s : Scan) (it : Iter) (first point : Bool) :=
  digits_loop.body it s.buf false first point s.whole s.frac s.count s.excess

variable {s t : Scan} {it rest : Iter} {b : U8} {i f m : ℕ} {first dot : Bool}

theorem advance {nextDot : Bool} (eq : s.body it first dot = .ok (.cont (t.nextArgs rest false nextDot))) :
    s.read it first dot = t.read rest false nextDot := by
  unfold Scan.body Scan.nextArgs at eq
  unfold Scan.read digits_loop
  conv => lhs; rw [loop.eq_1]
  simp only [eq, Std.bind_ok]

theorem finish {answer : Output} (eq : s.body it first dot = .ok (.done answer)) :
    s.read it first dot = .ok answer := by
  unfold Scan.body at eq
  unfold Scan.read digits_loop
  rw [loop.eq_1]
  simp only [eq, Std.bind_ok]

theorem point (lib : Library) (s : Scan) (first : Bool)
    (read : step it = .ok (some 46#u8, rest)) :
    s.read it first false = s.read rest false true := by
  have absent := lib.present 46#u8
  unfold step at read
  unfold compare at absent
  apply advance
  unfold Scan.body
  simp only [digits_loop.body, read, absent, Std.bind_ok, Std.uncurry_apply_pair,
    ite_false, ite_true, Bool.false_eq_true]
  rfl

end
end Feelite.ArithmeticLiteral
