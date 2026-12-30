import DivisionProof
import DivisionQuantumScalarDiscard

namespace Feelite.DivisionNormalizeCanonical

open Aeneas Aeneas.Std
open Feelite.DivisionSpec Feelite.DivisionCorePremises Feelite.DivisionProof
open feelite_decnum

/-- A local output invariant, including the saturated exponent case.
It is an auxiliary proof obligation, not a restriction on the input domain. -/
structure Canonical (stored : FixedExactDecimal) : Prop where
  zero : coefficientValue stored.coefficient = 0 →
    stored.exponent.val = 0 ∧ stored.negative = false
  reduced : coefficientValue stored.coefficient ≠ 0 →
    stored.exponent.val ≠ 2 ^ 63 - 1 →
    ¬ (10 : Int) ∣ signedCoefficient (coefficientValue stored.coefficient) stored.negative

private theorem coefficientValue_injective {left right : Uint256}
    (values : coefficientValue left = coefficientValue right) : left = right := by
  apply Aeneas.Std.Array.ext
  exact DivisionProof.wordsValue_injective (left.property.trans right.property.symm) values

private theorem signed_parts {left right : Nat} {negative negative' : Bool}
    (values : signedCoefficient left negative = signedCoefficient right negative')
    (zero : left = 0 → negative = false) (zero' : right = 0 → negative' = false) :
    left = right ∧ negative = negative' := by
  cases negative <;> cases negative' <;> simp_all [signedCoefficient]

/-- Equality of exact values determines all fields of canonical stored results.
Coefficients divisible by ten remain allowed at i64::MAX. -/
theorem canonical_unique {left right : FixedExactDecimal}
    (canonical : Canonical left) (canonical' : Canonical right)
    (values : exactValue left = exactValue right) : left = right := by
  by_cases zero : coefficientValue left.coefficient = 0
  · have zero' : coefficientValue right.coefficient = 0 :=
      (exactValue_zero_iff right).1 (values.symm.trans ((exactValue_zero_iff left).2 zero))
    have coefficients := coefficientValue_injective (zero.trans zero'.symm)
    have exponents : left.exponent = right.exponent :=
      (IScalar.eq_equiv left.exponent right.exponent).2
        ((canonical.zero zero).1.trans (canonical'.zero zero').1.symm)
    have signs := (canonical.zero zero).2.trans (canonical'.zero zero').2.symm
    cases left
    cases right
    simp_all
  · have zero' : coefficientValue right.coefficient ≠ 0 := by
      intro hz
      apply zero
      exact (exactValue_zero_iff left).1 (values.trans ((exactValue_zero_iff right).2 hz))
    have rational :
        (signedCoefficient (coefficientValue left.coefficient) left.negative : ℚ)
            * (10 : ℚ) ^ left.exponent.val =
        (signedCoefficient (coefficientValue right.coefficient) right.negative : ℚ)
            * (10 : ℚ) ^ right.exponent.val := by
      simpa only [exactValue, signedCoefficient, decimalValue_eq] using values
    have left_bound : left.exponent.val < (2 ^ 63 : Int) := left.exponent.hBounds.2
    have right_bound : right.exponent.val < (2 ^ 63 : Int) := right.exponent.hBounds.2
    have exponents_value : left.exponent.val = right.exponent.val := by
      rcases lt_trichotomy left.exponent.val right.exponent.val with hlt | heq | hgt
      · have reduced := canonical.reduced zero (by omega)
        exact (PublicClassificationSpecIndependent.normalForm_unique_le (Int.le_of_lt hlt) reduced rational).2
      · exact heq
      · have reduced := canonical'.reduced zero' (by omega)
        exact (PublicClassificationSpecIndependent.normalForm_unique_le (Int.le_of_lt hgt) reduced rational.symm).2.symm
    rw [exponents_value] at rational
    have signed : signedCoefficient (coefficientValue left.coefficient) left.negative =
        signedCoefficient (coefficientValue right.coefficient) right.negative := by
      exact_mod_cast mul_right_cancel₀
        (zpow_ne_zero right.exponent.val (by decide : (10 : ℚ) ≠ 0)) rational
    obtain ⟨magnitudes, signs⟩ := signed_parts signed
      (fun hz => (canonical.zero hz).2) (fun hz => (canonical'.zero hz).2)
    have coefficients := coefficientValue_injective magnitudes
    have exponents := (IScalar.eq_equiv left.exponent right.exponent).2 exponents_value
    cases left
    cases right
    simp_all

def SingleRunContract {C : Type} (magnitude : C → Nat) (f : NormalizeFn C) : Prop :=
  ∀ coefficient exp negative, InNormalizeDomain exp →
    ∃ result, f coefficient exp negative = .ok result ∧
      NormalizeObservation (normalizeInputValue (magnitude coefficient) exp negative) result ∧
      WidthCanonical result

theorem normalizePremise_of_singleRun {C : Type} {magnitude : C → Nat} {f : NormalizeFn C}
    (contract : SingleRunContract magnitude f) : NormalizePremise magnitude f := by
  constructor
  · intro coefficient exp negative domain
    obtain ⟨result, run, observation, _⟩ := contract coefficient exp negative domain
    exact ⟨result, run, observation⟩
  · intro coefficient exp negative result domain run
    obtain ⟨expected, returned, _, width⟩ := contract coefficient exp negative domain
    exact Result.ok_injective (returned.symm.trans run) ▸ width

theorem product_normalize_premise
    (contract : SingleRunContract coefficientValue extracted.normalize) :
    NormalizePremise coefficientValue extracted.normalize :=
  normalizePremise_of_singleRun contract

theorem divideFixed_from_singleRun
    (standard : StandardLibraryContracts extracted)
    (division : DivWordPremise extracted.divWord)
    (padding64 : ScalarPaddingPremise (fun n => n.val) extracted.padding64)
    (padding128 : ScalarPaddingPremise (fun n => n.val) extracted.padding128)
    (padding : PaddingPremise extracted.padding)
    (combination : CombinePremise extracted.combine)
    (quantum : QuantumPremise extracted.quantum)
    (normalization64 : SingleRunContract (fun n => n.val) extracted.normalize64)
    (normalization128 : SingleRunContract (fun n => n.val) extracted.normalize128)
    (normalization : SingleRunContract coefficientValue extracted.normalize) :
    divisionWithRoundingRange DivisionSpec.run ∧ CohortTarget DivisionSpec.run := by
  have contracts : Contracts :=
    ⟨standard, ⟨division, padding64, padding128, padding, combination,
      QuantumModelNarrow.word_quantum_contract standard,
      QuantumModelNarrow.double_word_quantum_contract standard, quantum,
      normalizePremise_of_singleRun normalization64,
      normalizePremise_of_singleRun normalization128,
      product_normalize_premise normalization⟩⟩
  exact ⟨checked_all contracts, cohort_holds contracts⟩

theorem canonical_zero : Canonical ⟨encode256 0, 0#i64, false⟩ := by
  constructor
  · intro _; exact ⟨rfl, rfl⟩
  · intro nonzero
    exact False.elim (nonzero (coefficientValue_encode256 (by decide)))

theorem canonical_saturated_ten :
    Canonical ⟨encode256 10, 9223372036854775807#i64, true⟩ := by
  constructor
  · intro zero
    have magnitude : coefficientValue (encode256 10) = 10 := coefficientValue_encode256 (by decide)
    simp only [magnitude] at zero
    contradiction
  · intro _ below_max
    exact False.elim (below_max rfl)

#print axioms canonical_unique
#print axioms normalizePremise_of_singleRun
#print axioms product_normalize_premise
#print axioms divideFixed_from_singleRun
#print axioms canonical_zero
#print axioms canonical_saturated_ten

end Feelite.DivisionNormalizeCanonical
