import DivisionIndependentTarget
import NormalizeInstances
import TrailingZeroRemainder

namespace Feelite.DivisionCorePremises

open Aeneas Aeneas.Std
open RadixCombineChecked (BorrowWord)
open feelite.Feelite.ExactComparisonPremiseModels (FirstMutPremise)

structure DivisionStandardPremisesFor (d : Dependencies)
    (sub : U64 → U64 → Bool → Result (U64 × Bool))
    (first : ∀ {T : Type}, Slice T → Result (Option T × (Option T → Slice T)))
    (find : SliceSearch.Find U64) : Prop where
  standard : StandardLibraryContracts d
  borrow : BorrowWord sub
  first : FirstMutPremise first
  search : SliceSearch.LastIndex find

def DivisionStandardPremises : Prop :=
  DivisionStandardPremisesFor extracted feelite_decnum.core.num.U64.borrowing_sub
    feelite_decnum.core.slice.Slice.first_mut DivisionWordSearch.find

end Feelite.DivisionCorePremises

namespace Feelite.DivisionProof

open Aeneas Aeneas.Std
open DivisionCorePremises DivisionSpec DecimalNormalization
open NormalizeExtractedBridge (exactPrimitives)

theorem normalizationZeros (p : StandardLibraryContracts extracted) :
    @TrailingZerosContract exactPrimitives := by
  intro w
  obtain ⟨n, run, count⟩ := p.trailingZeros64 w
  refine ⟨n, run, ?_, ?_⟩
  · by_cases zero : w.val = 0
    · exact (count.1 zero).le
    · have bound := U64.lt_succ_max w
      change w.val < 2 ^ 64 at bound
      by_contra! large
      exact (not_le_of_gt bound) ((Nat.pow_le_pow_right (by decide) large.le).trans
        (Nat.le_of_dvd (Nat.pos_of_ne_zero zero) (count.2 zero).1))
  · intro k bound
    by_cases zero : w.val = 0
    · simp [zero, count.1 zero, bound]
    · exact ⟨(count.2 zero).2 k, fun le => dvd_trans (pow_dvd_pow 2 le) (count.2 zero).1⟩

theorem contracts_from_standard (p : DivisionStandardPremises) : Contracts := by
  obtain ⟨standard, borrow, first, search⟩ := p
  have zeros := normalizationZeros standard
  have firstWord : QuantumPrimitiveContracts.FirstWordMut := by
    intro s x xs _ shape
    obtain ⟨put, run, written⟩ := first s
    simp only [shape, List.head?_cons] at run written
    refine ⟨put, run, fun w => ?_⟩
    rw [written w]
    simp [Slice.setAtNat, shape]
  have padding64 : ScalarPaddingPremise (fun n => n.val) extracted.padding64 :=
    TrailingZeros.strip_u64_correct
  have padding128 : ScalarPaddingPremise (fun n => n.val) extracted.padding128 :=
    padding128_extracted zeros
  have padding : PaddingPremise extracted.padding := padding256_extracted zeros search
  exact contracts_from_normalization standard borrow firstWord search padding64 padding128 padding
    (normalize64_extracted standard.carryingMulAdd first)
    (normalize128_extracted zeros standard.carryingMulAdd first)
    (normalize256_extracted zeros search standard.carryingMulAdd first)

end Feelite.DivisionProof

namespace Feelite.DivisionFinalStatementTypes

def divideFixedCohortFromStandard : Prop :=
  DivisionSpec.DecimalDivisionCohortStatement DivisionCorePremises.DivisionStandardPremises

end Feelite.DivisionFinalStatementTypes

theorem divideFixed_holds :
    Feelite.DivisionCorePremises.DivisionStandardPremises →
      Feelite.DivisionProof.divisionWithRoundingRange Feelite.DivisionSpec.run :=
  fun p => Feelite.DivisionProof.checked_all (Feelite.DivisionProof.contracts_from_standard p)

theorem divideFixedCohort_holds : Feelite.DivisionFinalStatementTypes.divideFixedCohortFromStandard :=
  fun p => Feelite.DivisionProof.cohort_holds (Feelite.DivisionProof.contracts_from_standard p)

theorem divideFixedIndependent_holds :
    Feelite.DivisionCorePremises.DivisionStandardPremises →
      Feelite.DivisionSpecIndependent.TargetFor Feelite.DivisionSpec.run :=
  fun p => Feelite.DivisionProof.independent_target_of_contracts (Feelite.DivisionProof.contracts_from_standard p)
