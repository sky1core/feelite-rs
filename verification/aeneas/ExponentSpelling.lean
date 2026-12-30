import ExponentName

namespace Feelite.NumericLexer

open Aeneas Aeneas.Std
open LexerExtract.«syntax».token (Lexer exponent_width)
open LexerExtract.«syntax».names (name_prefix_len name_prefix_len_loop ascii_name_char)
open NumericWidth (ascii Counting remaining whole fraction spelling)
open AtomExtract.«syntax».token (Token TokenKind)

noncomputable section

def exponentPart (e : U8) (xs ys : List U8) : List U8 :=
  e :: (xs.take (xs.length - ys.length) ++ whole ys)

theorem exponentPart_eq (e : U8) {xs ys : List U8} (sign : AfterSign xs ys) :
    exponentPart e xs ys ++ remaining ys = e :: xs ∧
    (exponentPart e xs ys).length = (e :: xs).length - ys.length + (whole ys).length := by
  have pre : xs.take (xs.length - ys.length) ++ ys = xs ∧ ys.length ≤ xs.length := by
    rcases sign with ⟨eq, _⟩ | ⟨b, eq, _⟩
    · simp [eq]
    · simp [eq]
  unfold exponentPart
  refine ⟨by rw [List.cons_append, List.append_assoc, NumericWidth.before, pre.1], ?_⟩
  simp only [List.length_cons, List.length_append, List.length_take]
  omega

theorem exponentAscii {e : U8} {xs ys : List U8}
    (letter : Marker e) (sign : AfterSign xs ys) : Ascii (exponentPart e xs ys) := by
  intro b h
  rcases List.mem_cons.mp h with eq | more
  · subst b
    unfold Marker at letter
    omega
  rcases List.mem_append.mp more with start | tail
  · rcases sign with ⟨eq, _⟩ | ⟨a, eq, pm⟩
    · simp [eq] at start
    · simp [eq] at start
      unfold Sign at pm
      subst a
      omega
  · have hi := NumericWidth.numerals ys b tail
    omega

def Stops (raw back : List U8) : Prop :=
  (∃ b ∈ raw, Separator b false) ∨ Follower back

theorem stops (lib : Library) (rest : Str) (valid : Valid rest.val) (raw back : List U8)
    (eq : raw ++ back = rest.val) (small : Ascii raw) (stop : Stops raw back) :
    ∃ n, name_prefix_len rest false = .ok n ∧ n.val ≤ raw.length := by
  suffices hit : ∃ k, k ≤ raw.length ∧ ∀ b, rest.val[k]? = some b → Separator b false by
    obtain ⟨k, le, first⟩ := hit
    have left : raw <+: rest.val := ⟨back, eq⟩
    have pre : rest.val.take k <+: raw := by
      rw [← eq, List.take_append_of_le_length le]
      exact List.take_prefix _ _
    obtain ⟨n, result, bound⟩ := nameBounded lib rest valid k (le.trans left.length_le)
      (fun b h => small b (pre.subset h)) first
    exact ⟨n, result, bound.trans le⟩
  rcases stop with ⟨b, h, lo⟩ | sep
  · obtain ⟨i, lt, atPos⟩ := List.mem_iff_getElem.mp h
    refine ⟨i, lt.le, ?_⟩
    intro a h
    rw [← eq, List.getElem?_append_left lt, List.getElem?_eq_getElem lt, atPos] at h
    exact Option.some.inj h ▸ lo
  · refine ⟨raw.length, le_rfl, ?_⟩
    intro b h
    apply sep b
    rw [← eq, List.getElem?_append_right le_rfl, Nat.sub_self] at h
    exact h

end
end Feelite.NumericLexer
