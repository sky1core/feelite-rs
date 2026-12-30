import ExactDecimalArithmeticAssembly
import ExactDecimalArithmeticFinalStatementTypes
import ExactDecimalArithmeticSpecEquivalence

namespace Feelite.ExactDecimalArithmeticProof

open ExactDecimalArithmeticPremises ExactDecimalArithmeticSpec ExactDecimalArithmeticCanonical ExactDecimalArithmeticFinalStatementTypes

theorem canonical_holds : canonical := by
  intro c op a b
  obtain ⟨r, hr, valid, _⟩ := kernel_correct c op a b
  exact ⟨r, hr, valid⟩

theorem arithmetic_holds : arithmetic := by
  intro c op a b
  obtain ⟨r, hr, valid⟩ := canonical_holds c op a b
  exact ⟨r, hr, valid.1⟩

theorem independent_holds : independent := by
  intro c
  apply (ExactDecimalArithmeticSpecEquivalence.target_iff _).mp
  intro op a b
  obtain ⟨r, hr, valid⟩ := arithmetic_holds c op a b
  exact ⟨resultView r, by simp only [hr, Aeneas.Std.bind_ok], valid⟩

theorem success_holds : success := by
  intro c op a b
  obtain ⟨r, hr, valid⟩ := arithmetic_holds c op a b
  rw [hr]
  cases r with
  | Ok stored =>
    refine ⟨fun _ => ?_, fun _ => ⟨stored, rfl⟩⟩
    change exactValue (toFixed stored) = _ at valid
    exact valid ▸ stored_fits (toFixed stored)
  | Err error =>
    cases error
    refine ⟨?_, fun fits => (valid fits).elim⟩
    rintro ⟨stored, hs⟩
    cases Aeneas.Std.Result.ok_injective hs

theorem representation_holds : representation := by
  intro c op a b op' a' b' equal
  obtain ⟨r, hr, left, wl⟩ := kernel_correct c op a b
  obtain ⟨r', hr', right, wr⟩ := kernel_correct c op' a' b'
  rw [equal] at left
  rw [hr, hr', correct_result_unique left right wl wr]

#print axioms canonical_holds
#print axioms arithmetic_holds
#print axioms independent_holds
#print axioms success_holds
#print axioms representation_holds

end Feelite.ExactDecimalArithmeticProof
