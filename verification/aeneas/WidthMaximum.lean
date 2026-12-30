import WidthMatch

namespace Feelite.NumericWidth

open Aeneas Aeneas.Std
open ArithmeticLiteral (written Numerals Token)
open WidthExtract.«syntax».token (numeric_width)

noncomputable section

structure Read (source : Str) (span : feelite.diagnostic.Span) (raw : Str) (s : Slice U8) (n : Usize) : Prop where
  start : s.val = source.val.drop span.start.val
  run : numeric_width s = .ok n
  positive : 0 < n.val
  stop : span.start.val + n.val = span.end.val
  slice : raw.val = s.val.take n.val

def Candidate (xs : List U8) (k : ℕ) : Prop :=
  ∃ whole frac, Numerals whole ∧ Numerals frac ∧ 0 < whole.length + frac.length ∧
    written whole frac <+: xs ∧ (written whole frac).length = k

theorem nonempty (a b : List U8) :
    0 < (written a b).length ↔ 0 < a.length + b.length := by
  unfold written
  split
  next h => simp [h]
  next h =>
    have len := List.length_pos_iff.mpr h
    simp only [List.length_append, List.length_cons]
    omega

theorem candidate {xs : List U8} {k : ℕ} (h : Candidate xs k) :
    0 < k ∧ k ≤ (spelling xs).length := by
  obtain ⟨a, b, ha, hb, nonzero, ⟨tail, rfl⟩, rfl⟩ := h
  exact ⟨(nonempty _ _).mpr nonzero, longest a b tail ha hb⟩

def Checks.longest : Prop :=
  Counting → ∀ s : Slice U8, ∃ n, numeric_width s = .ok n ∧ n.val ≤ s.val.length ∧
    (n.val = 0 ↔ ¬ ∃ k, Candidate s.val k) ∧
    (0 < n.val → Candidate s.val n.val) ∧
    (∀ k, Candidate s.val k → k ≤ n.val) ∧
    (∀ raw : Str, 0 < n.val → raw.val = s.val.take n.val →
      Token raw (whole s.val) (fraction (remaining s.val)))

theorem maximum : Checks.longest := by
  intro lib s
  obtain ⟨n, run, len⟩ := matched lib s
  refine ⟨n, run, ?_⟩
  rw [len]
  have valid : 0 < (spelling s.val).length → Candidate s.val (spelling s.val).length := by
    intro large
    exact ⟨_, _, numerals _, fractional _, (nonempty _ _).mp large, piece _, rfl⟩
  refine ⟨(piece _).length_le, ?_, valid, fun _ h => (candidate h).2, token s.val⟩
  constructor
  · rintro zero ⟨k, start⟩
    obtain ⟨pos, le⟩ := candidate start
    omega
  · intro missing
    exact Nat.eq_zero_of_not_pos (fun pos => missing ⟨_, valid pos⟩)

end
end Feelite.NumericWidth
