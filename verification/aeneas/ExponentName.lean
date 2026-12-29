import ExponentWidth
import LexerNumber

namespace Feelite.NumericLexer

open Aeneas Aeneas.Std
open LexerExtract.«syntax».token (Lexer exponent_width)
open LexerExtract.«syntax».names (name_prefix_len name_prefix_len_loop ascii_name_char)
open NumericWidth (ascii Counting remaining whole fraction spelling)
open AtomExtract.«syntax».token (Token TokenKind)

noncomputable section

open NumberInputs (checked)

theorem nameTest (b : U8) : ∃ accept, ascii_name_char b false = .ok accept := by
  have alpha : ∃ a, LexerExtract.core.num.U8.is_ascii_alphabetic b = .ok a := by
    unfold LexerExtract.core.num.U8.is_ascii_alphabetic
    split_ifs <;> exact ⟨_, rfl⟩
  obtain ⟨a, test⟩ := alpha
  rw [ascii_name_char, test, Std.bind_ok]
  cases a
  · simp only [Bool.false_eq_true, ite_false]
    split
    · exact ⟨true, rfl⟩
    · exact ⟨ascii b, NumericWidth.ascii_eq b⟩
  · exact ⟨true, rfl⟩

theorem asciiStep (lib : Library) (s : Str) (valid : Valid s.val) (i : Usize) (b : U8)
    (atPos : s.val[i.val]? = some b) (small : b.val < 128) :
    name_prefix_len_loop.body s false i =
      (do let ok ← ascii_name_char b false
          if ok then
            let n ← i + 1#usize
            .ok (.cont n)
          else .ok (.done i)) := by
  have raw := lib.asBytes s valid
  unfold bytes at raw
  have low : b ≤ 127#u8 := by change b.val ≤ 127; omega
  rw [name_prefix_len_loop.body, raw, Std.bind_ok, atIndex, Std.bind_ok, atPos]
  simp only [Bool.false_eq_true, ite_false, Std.bind_ok, LexerExtract.core.num.U8.is_ascii,
    low, decide_true, ite_true]

theorem stopHere (lib : Library) (s : Str) (valid : Valid s.val) (i : Usize)
    (stop : ∀ b, s.val[i.val]? = some b → Separator b false) :
    name_prefix_len_loop.body s false i = .ok (.done i) := by
  cases pos : s.val[i.val]? with
  | none =>
    have raw := lib.asBytes s valid
    unfold bytes at raw
    rw [name_prefix_len_loop.body, raw, Std.bind_ok, atIndex, Std.bind_ok, pos]
  | some b =>
    have low := stop b pos
    rw [asciiStep lib s valid i b pos low.1, other b false low]
    simp only [Std.bind_ok, Bool.false_eq_true, ite_false]

theorem nameBounded (lib : Library) (s : Str) (valid : Valid s.val)
    (k : ℕ) (limit : k ≤ s.val.length) (small : Ascii (s.val.take k))
    (stop : ∀ b, s.val[k]? = some b → Separator b false) :
    ∃ n, name_prefix_len s false = .ok n ∧ n.val ≤ k := by
  suffices aux : ∀ (fuel : ℕ) (i : Usize), i.val + fuel = k →
      ∃ n, name_prefix_len_loop s false i = .ok n ∧ n.val ≤ k by
    exact aux k 0#usize (by simp)
  intro fuel
  induction fuel with
  | zero =>
    intro i size
    have last := stopHere lib s valid i (by rw [show i.val = k by omega]; exact stop)
    refine ⟨i, ?_, by omega⟩
    rw [name_prefix_len_loop, loop.eq_1]
    simp only [last, Std.bind_ok]
  | succ fuel ih =>
    intro i size
    have inside : i.val < s.val.length := by omega
    let b := s.val[i.val]
    have pos : s.val[i.val]? = some b := List.getElem?_eq_getElem inside
    have mem : b ∈ s.val.take k := by
      apply List.mem_of_getElem?
      rw [List.getElem?_take_of_lt (show i.val < k by omega)]
      exact pos
    have step := asciiStep lib s valid i b pos (small b mem)
    obtain ⟨ok, test⟩ := nameTest b
    rw [test, Std.bind_ok] at step
    cases ok with
    | false =>
      refine ⟨i, ?_, by omega⟩
      rw [name_prefix_len_loop, loop.eq_1]
      simp only [step, Bool.false_eq_true, ite_false, Std.bind_ok]
    | true =>
      obtain ⟨j, run, next⟩ := checked (UScalar.add_spec (x := i) (y := 1#usize)
        (by rw [UScalar.max_USize_eq]; change i.val + 1 ≤ Usize.max; exact inside.trans_le s.property))
      change j.val = i.val + 1 at next
      obtain ⟨n, done, le⟩ := ih j (by omega)
      refine ⟨n, ?_, le⟩
      rw [name_prefix_len_loop, loop.eq_1]
      simp only [step, ite_true, run, Std.bind_ok]
      exact done

end
end Feelite.NumericLexer
