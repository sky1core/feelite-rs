import LiteralSequence
import DecimalClassification

namespace Feelite.ArithmeticLiteral

open Aeneas Aeneas.Std
open BoundarySpec DecimalStorage
open RestatementView (stored)
open LiteralExtract.number.literal (digits DECIMAL_DIGITS)
open NumberLiteral (FoldPremise actualFold)
open NumberConstructionSpec (literalValue)
open feelite.number.literal (DecimalDigits)

noncomputable section

variable {raw : Str} {whole frac : List U8}

def Admitted (raw : Str) (whole frac : List U8) : Prop :=
  raw.val.length ≤ 41 ∧ whole.length ≤ 38 ∧ frac.length ≤ 38 ∧ Fits 38 (meaning whole frac)

def Produced (d : DecimalDigits) (q : ℚ) : Prop :=
  Within d ∧ literalValue d = q ∧
    ∃ n, d.into_number = .ok n ∧ Holds (stored n) q ∧ (stored n).2 = .Ok ()

def Decision (raw : Str) (whole frac : List U8) : Prop :=
  let actual := digits raw .Bare
  let expected := meaning whole frac
  (41 < raw.val.length → actual = .ok (.Err .TooLong)) ∧
  (raw.val.length ≤ 41 → 38 < whole.length ∨ 38 < frac.length →
    actual = .ok (.Err .TooManyWrittenDigits)) ∧
  (raw.val.length ≤ 41 → whole.length ≤ 38 → frac.length ≤ 38 → ¬ Fits 38 expected →
    actual = .ok (.Err .OutsideNumericDomain)) ∧
  (Admitted raw whole frac → ∃ d, actual = .ok (.Ok d) ∧ Produced d expected)

def Checks.decision : Prop :=
  Library → FoldPremise actualFold → ∀ raw whole frac, Token raw whole frac → Decision raw whole frac

theorem decision : Checks.decision := by
  intro lib fold raw whole frac tok
  refine ⟨(width lib raw).1, ?_, ?_⟩
  · intro bytes excess
    obtain ⟨s, scan, actual⟩ := consume lib tok bytes
    have left := scan.left
    have right := scan.right
    rw [actual, Scan.result]
    have high : s.whole > DECIMAL_DIGITS ∨ s.frac > DECIMAL_DIGITS := by
      change 38 < s.whole.val ∨ 38 < s.frac.val
      omega
    split
    · rfl
    · rw [ite_eq_left (high.resolve_left (by assumption))]
  · have run : ∀ (_ : raw.val.length ≤ 41) (_ : whole.length ≤ 38) (_ : frac.length ≤ 38),
        (¬ Fits 38 (meaning whole frac) ∧ digits raw .Bare = .ok (.Err .OutsideNumericDomain)) ∨
        (Fits 38 (meaning whole frac) ∧ ∃ d, digits raw .Bare = .ok (.Ok d) ∧
          Produced d (meaning whole frac)) := by
      intro bytes wh fr
      obtain ⟨s, scan, actual⟩ := consume lib tok bytes
      have left : ¬ s.whole > DECIMAL_DIGITS := by
        change ¬ 38 < s.whole.val; rw [scan.left]; omega
      have right : ¬ s.frac > DECIMAL_DIGITS := by
        change ¬ 38 < s.frac.val; rw [scan.right]; omega
      rw [actual, Scan.result, ite_eq_right left, ite_eq_right right]
      split
      next lost => exact .inl ⟨scan.digits.outside lost frac.length, rfl⟩
      next saved =>
        obtain ⟨d, packed, within, same⟩ := pack scan (tok.size bytes) wh fr
          (Bool.eq_false_iff.mpr saved)
        change literalValue d = meaning whole frac at same
        obtain ⟨n, built, holds, domain⟩ := convert fold d within
        rw [same] at holds
        have classified := DecimalClassification.classification (stored n).1.coefficient
          (stored n).1.exponent (stored n).1.negative (stored n).2 holds.2
        have fits : Fits 38 (value (stored n)) := by
          rw [value, BoundaryCommon.valueOf_eq]
          exact classified.mp domain
        rw [holds.1] at fits
        exact .inr ⟨fits, d, by simp only [packed, Std.bind_ok], within, same, n, built, holds, domain⟩
    constructor
    · intro bytes wh fr outside
      exact ((run bytes wh fr).resolve_right fun h => outside h.1).2
    · rintro ⟨bytes, wh, fr, inside⟩
      exact ((run bytes wh fr).resolve_left fun h => h.1 inside).2

theorem accept (h : Decision raw whole frac) {d : DecimalDigits}
    (run : digits raw .Bare = .ok (.Ok d)) :
    Admitted raw whole frac ∧ Produced d (meaning whole frac) := by
  have bytes : raw.val.length ≤ 41 := by
    by_contra! long
    cases Result.ok_injective ((h.1 long).symm.trans run)
  have writtenOk : whole.length ≤ 38 ∧ frac.length ≤ 38 := by
    by_contra! tooWide
    cases Result.ok_injective ((h.2.1 bytes (by omega)).symm.trans run)
  have fits : Fits 38 (meaning whole frac) := by
    by_contra outside
    cases Result.ok_injective ((h.2.2.1 bytes writtenOk.1 writtenOk.2 outside).symm.trans run)
  have allowed : Admitted raw whole frac := ⟨bytes, writtenOk.1, writtenOk.2, fits⟩
  obtain ⟨a, made, value⟩ := h.2.2.2 allowed
  cases Result.ok_injective (made.symm.trans run)
  exact ⟨allowed, value⟩

end
end Feelite.ArithmeticLiteral
