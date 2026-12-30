import BoundaryFinalStatementTypes
import BoundaryCommon
import CoreWorld.IntegerProjectionIntegerParity
import CoreWorld.IntegerProjectionSpecEquivalence

namespace Feelite.BoundaryParityProof

open Aeneas Aeneas.Std
open BoundarySpec BoundaryCommon
open PublicClassificationSpec (FixedExactDecimal valueOf)
open feelite.Feelite

theorem value_eq (x : FixedExactDecimal) : IntegerProjectionSpecIndependent.value x = valueOf x :=
  (IntegerProjectionSpecEquivalence.exactValue_eq_value x).symm

theorem holds : BoundaryFinalStatementTypes.parity := by
  intro parity first span test operation input reads
  let decimal := (RestatementView.stored input).1
  have operand := BoundaryFinalStatementTypes.operand_of_search
    parity.rPositionHolds input (fun notNarrow => reads.resolve_left notNarrow)
  have run := IntegerProjectionProofs.integerParity_holds parity first decimal
  have allowed := (IntegerProjectionSpecEquivalence.integerParity_allowed_iff decimal _).1 rfl
  dsimp only
  obtain ⟨ref, refRun⟩ := BoundaryFinalStatementTypes.operand_returns parity.rPositionHolds decimal
  have kernel : feelite.feelite_decnum.fixed_index.integer_parity ref = .ok (IntegerProjectionSpec.requiredIntegerParity decimal) := by
    have refRun' : IntegerProjectionSpec.operand decimal = .ok ref := refRun
    simpa only [refRun', Std.bind_ok] using run
  have read : feelite.number.Number.exact_operand_ref input = .ok ref :=
    operand.trans refRun
  simp only [feelite.eval.builtin_scalar.parity, read, kernel, Std.bind_ok]
  generalize IntegerProjectionSpec.requiredIntegerParity decimal = required at allowed ⊢
  have same : ∀ {k n : ℤ}, value (RestatementView.stored input) = k →
      IntegerProjectionSpecIndependent.value decimal = n → k = n := by
    intro k n left right
    rw [value_eq] at right
    exact Int.cast_injective (α := ℚ) (left.symm.trans right)
  cases required with
  | Even =>
    obtain ⟨n, integer, even⟩ := allowed
    refine ⟨fun _ _ _ => by cases test <;> rfl, fun k integer' odd' => ?_, fun none => ?_⟩
    · rw [same integer' integer] at odd'
      exact absurd even (Int.not_even_iff_odd.mpr odd')
    · exact absurd (by rw [value, ← value_eq]; exact integer) (none n)
  | Odd =>
    obtain ⟨n, integer, odd''⟩ := allowed
    refine ⟨fun k integer' even => ?_, fun _ _ _ => by cases test <;> rfl, fun none => ?_⟩
    · rw [same integer' integer] at even
      exact absurd even (Int.not_even_iff_odd.mpr odd'')
    · exact absurd (by rw [value, ← value_eq]; exact integer) (none n)
  | Fractional =>
    have fractional : ∀ k : ℤ, value (RestatementView.stored input) ≠ k := by
      intro k integer
      exact allowed ⟨k, by rw [value_eq]; exact integer⟩
    exact ⟨fun k integer _ => absurd integer (fractional k),
      fun k integer _ => absurd integer (fractional k), fun _ => ⟨_, rfl⟩⟩

end Feelite.BoundaryParityProof
