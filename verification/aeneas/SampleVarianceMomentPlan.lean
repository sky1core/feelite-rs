import SampleVarianceMomentSpec
import ScaledRadicandJoin
import SumDecimalAlignmentPremises

namespace Feelite.SampleVarianceMoment

open Aeneas.Std
open SampleVarianceMomentSpec
open DivisionSpec (FixedExactDecimal coefficientValue)
open DivisionCorePremises (radix)

theorem satisfiable : Satisfiable := by
  obtain ⟨⟨r, s, divide, hr, hs, hd, hp, hm⟩, _⟩ := ScaledRadicand.satisfiable
  obtain ⟨a, ha⟩ := SumDecimalAlignment.satisfiable
  let shared := { a with rPosition := r.rPosition, mapOr := r.mapOr }
  exact ⟨r, s, divide, shared, hr, hs, hd, hp, hm,
    ⟨hr.rPosition, hr.mapOr, ha.mul, ha.first⟩, rfl, rfl, ha.mul⟩

private theorem minimum (ys : List FixedExactDecimal) :
    ys = [] ∨ ∃ x ∈ ys, ∀ y ∈ ys, x.exponent.val ≤ y.exponent.val := by
  induction ys with
  | nil => exact Or.inl rfl
  | cons a ys ih =>
    right
    rcases ih with rfl | ⟨x, hx, low⟩
    · exact ⟨a, by simp, by simp⟩
    rcases le_total a.exponent.val x.exponent.val with first | later
    · refine ⟨a, List.mem_cons_self, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | tail
      · exact le_rfl
      · exact first.trans (low y tail)
    · refine ⟨x, List.mem_cons_of_mem a hx, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | tail
      · exact later
      · exact low y tail

theorem basis : BasisStatement := by
  intro xs
  rcases minimum (nonzero xs) with empty | ⟨x, mem, low⟩
  · exact ⟨0#i64, by simp [empty], Or.inl ⟨empty, rfl⟩⟩
  · exact ⟨x.exponent, low, Or.inr ⟨x, mem, rfl⟩⟩

theorem denominator_wide (n : Nat) (lower : 2 ≤ n) (upper : n < radix) :
    ∃ d : U128, 0 < d.val ∧ d.val = n * (n - 1) := by
  have positive : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
  have le : n ≤ 2 ^ 64 - 1 := by unfold radix at upper; omega
  have fits : n * (n - 1) < 2 ^ UScalarTy.U128.numBits :=
    (Nat.mul_le_mul le ((Nat.sub_le n 1).trans le)).trans_lt (by decide)
  exact ⟨U128.ofNatCore _ fits, positive, rfl⟩

theorem denominator : DenominatorStatement := by
  intro n lower upper
  have positive : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
  have bound := Nat.mul_le_mul upper (le_trans (Nat.sub_le n 1) upper)
  have fits : n * (n - 1) < 2 ^ 64 := by omega
  exact ⟨by unfold radix; omega, U64.ofNatCore _ fits, positive, rfl⟩

end Feelite.SampleVarianceMoment
