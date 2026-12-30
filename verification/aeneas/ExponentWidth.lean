import ExponentDigits

namespace Feelite.NumericLexer

open Aeneas Aeneas.Std
open LexerExtract.«syntax».token (Lexer exponent_width)
open LexerExtract.«syntax».names (name_prefix_len name_prefix_len_loop ascii_name_char)
open NumericWidth (ascii Counting remaining whole fraction spelling)
open AtomExtract.«syntax».token (Token TokenKind)

noncomputable section

open NumericWidth (Counts)
open NumberInputs (checked)
open LexerExtract.core.str.Str (strip_prefix)

def Marker (b : U8) := b.val = 101 ∨ b.val = 69

def Sign (b : U8) := b.val = 43 ∨ b.val = 45

def AfterSign (xs ys : List U8) : Prop :=
  (xs = ys ∧ ∀ b, xs[0]? = some b → ¬Sign b) ∨ ∃ b, xs = b :: ys ∧ Sign b

structure Stripping : Prop where
  marker : ∀ (s : Str) (b : U8) bs, Valid s.val → s.val = b :: bs → Marker b →
    ∃ t, strip_prefix s (Array.make 2#usize ['e', 'E']) = .ok (some t) ∧ t.val = bs
  sign : ∀ (s : Str) (b : U8) bs, Valid s.val → s.val = b :: bs → Sign b →
    ∃ t, strip_prefix s (Array.make 2#usize ['+', '-']) = .ok (some t) ∧ t.val = bs
  unsigned : ∀ (s : Str), Valid s.val → (∀ b, s.val[0]? = some b → ¬Sign b) →
    strip_prefix s (Array.make 2#usize ['+', '-']) = .ok none
  branch : ∀ t : Str, tryOption (some t) = .ok (.Continue t)

theorem dropOne {b : U8} {xs : List U8} (valid : Valid (b :: xs)) (lo : b.val < 128) :
    Valid xs := by
  have ok := cut valid (n := 1) (by simp) (by simpa [Ascii] using lo)
  exact ok.2.2

theorem start (lib : Stripping) (s : Str) (valid : Valid s.val)
    (ys : List U8) (sign : AfterSign s.val ys) :
    ∃ opt, strip_prefix s (Array.make 2#usize ['+', '-']) = .ok opt ∧
      (core.option.Option.unwrap_or opt s).val = ys ∧ ys.length ≤ s.val.length := by
  rcases sign with ⟨eq, first⟩ | ⟨b, eq, pm⟩
  · exact ⟨none, lib.unsigned s valid first, eq, by rw [eq]⟩
  · obtain ⟨t, run, e⟩ := lib.sign s b ys valid eq pm
    exact ⟨some t, run, e, by simp [eq]⟩

def Width (s : Str) (ys : List U8) : Prop :=
  ((whole ys).length = 0 → exponent_width s = .ok none) ∧
  (0 < (whole ys).length → ∃ n, exponent_width s = .ok (some n) ∧
    n.val = s.val.length - ys.length + (whole ys).length ∧ n.val ≤ s.val.length)

theorem width (lib : ArithmeticLiteral.Library) (cnt : Counts expOps) (strips : Stripping)
    (s : Str) (valid : Valid s.val) {e : U8} {xs ys : List U8}
    (input : s.val = e :: xs) (letter : Marker e) (sign : AfterSign xs ys) :
    Width s ys := by
  obtain ⟨t, out, eq⟩ := strips.marker s e xs valid input letter
  have tail : Valid t.val := by
    rw [eq]
    unfold Marker at letter
    exact dropOne (input ▸ valid) (b := e) (by omega)
  obtain ⟨opt, run, same, le⟩ := start strips t tail ys (eq.symm ▸ sign)
  have branch := strips.branch t
  unfold tryOption at branch
  let u := core.option.Option.unwrap_or opt t
  obtain ⟨it, d, stream, scan, count⟩ := scanned lib cnt u
  change u.val = ys at same
  rw [same] at count
  obtain ⟨l, len, length⟩ := lib.length s
  obtain ⟨m, rest, amount⟩ := lib.length u
  rw [same] at amount
  rw [input, List.length_cons] at length
  rw [eq] at le
  have digits : (whole ys).length ≤ ys.length := (List.takeWhile_prefix ascii).length_le
  obtain ⟨w, sub, val, _⟩ := checked (UScalar.sub_spec (x := l) (y := m) (by omega))
  have limit := s.property
  rw [input, List.length_cons] at limit
  obtain ⟨n, add, bound⟩ := checked (UScalar.add_spec (x := w) (y := d)
    (by rw [UScalar.max_USize_eq]; omega))
  have sameLength : n.val = s.val.length - ys.length + (whole ys).length := by
    rw [input, List.length_cons]
    omega
  have within : n.val ≤ s.val.length := by rw [input, List.length_cons]; omega
  unfold ArithmeticLiteral.Bytes at stream
  unfold ArithmeticLiteral.Len at len rest
  unfold expOps startDigits NumericWidth.digitTest at scan
  unfold u at stream rest
  unfold Width
  simp only [exponent_width, out, Std.bind_ok, branch, run, lift, stream,
    core.iter.traits.iterator.Iterator.take_while.trait_default,
    core.iter.traits.iterator.Iterator.take_while.default]
  erw [scan, Std.bind_ok]
  constructor
  · intro empty
    have z : d = 0#usize := (UScalar.eq_equiv ..).mpr (count.trans empty)
    simp [z]
  · intro positive
    have nz : d ≠ 0#usize := by rw [ne_eq, UScalar.eq_equiv]; change ¬d.val = 0; omega
    exact ⟨n, by simp only [nz, ite_false, len, Std.bind_ok, rest, sub, add], sameLength, within⟩
end
end Feelite.NumericLexer
