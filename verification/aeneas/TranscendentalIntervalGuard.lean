import TranscendentalIntervalKernelBoundary
import ExpLogKernelPremiseModel

namespace Feelite.TranscendentalIntervalGuard

open Aeneas Aeneas.Std feelite_decnum
open DivisionSpec (FixedExactDecimal coefficientValue decimalValue)
open TranscendentalIntervalKernelSpec (MulAdd)
open private extractedRPosition from DivisionCorePremises
open private scale_words_full scale_correct cmp_mag from TranscendentalIntervalKernelBoundary

def RPositionPremise (search : AggregateDecimalDownshiftSpec.Search) : Prop := DivisionCorePremises.RPositionPremise search

def GuardWithRequiredContracts : Prop :=
  MulAdd core.num.U64.carrying_mul_add →
  CompareFour (payload.compare_equal_width core.cmp.OrdU64) →
  FirstMutEmpty core.slice.Slice.first_mut →
  (∀ x y : I64, ∃ z, core.num.I64.abs_diff x y = .ok z ∧
    z.val = (x.val - y.val).natAbs) →
  RPositionPremise extractedRPosition →
  ∀ x : FixedExactDecimal, coefficientValue x.coefficient ≠ 0 →
    ∃ r, fixed_compare.fixed_parts_order (x.coefficient, x.exponent, false)
        (Array.make 4#usize [100#u64, 0#u64, 0#u64, 0#u64], 0#i64, false) = .ok r ∧
      (0 ≤ r.val ↔ (100 : ℚ) ≤ decimalValue (coefficientValue x.coefficient) x.exponent.val)

theorem guard : GuardWithRequiredContracts := by
  intro mul cmp first absDiff search
  exact guardOfReading mul cmp first absDiff (fun it start width => search it start (.inl width))

theorem satisfiableWithGuardSearch :
    ∃ search index iterCmp wordCmp orderEq combineWords divideWords removePadding
      multiplyWords mulAddWords orderingIsGe first absDiff fromU32 fromU8 countDigits unsignedAbsI128,
      ExpLogKernelPremiseModel.PremisesFor search index iterCmp wordCmp orderEq combineWords divideWords removePadding
        multiplyWords mulAddWords orderingIsGe first absDiff fromU32 fromU8 countDigits unsignedAbsI128 ∧
      RPositionPremise search := by
  obtain ⟨search, index, iterCmp, wordCmp, orderEq, combineWords, divideWords, removePadding,
    multiplyWords, mulAddWords, orderingIsGe, first, absDiff, fromU32, fromU8, countDigits,
    unsignedAbsI128, model⟩ := ExpLogKernelPremiseModel.satisfiable
  exact ⟨search, index, iterCmp, wordCmp, orderEq, combineWords, divideWords, removePadding,
    multiplyWords, mulAddWords, orderingIsGe, first, absDiff, fromU32, fromU8, countDigits,
    unsignedAbsI128, model, fun it start _ => model.align.rPosition it start⟩


#print axioms scale_words_full
#print axioms scale_correct
#print axioms cmp_mag
#print axioms compareFour_of_comparison
#print axioms guard
#print axioms satisfiableWithGuardSearch
#print axioms guard_of_contracts

end Feelite.TranscendentalIntervalGuard
