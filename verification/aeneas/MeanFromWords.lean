import AggregateArithmetic
import AggregateContracts
import DecimalMean
import MedianOrder

namespace Feelite.MeanFromWords

open Aeneas Aeneas.Std
open DecimalStorage (Fits)
open SumGroupsSpec (Group)
open SumBandFoldSpec (total)
open DivisionSpec (exactValue)
open AggregateTerms (Sorts sortBy)
open feelite_decnum

theorem fourWords (base : AggregateArithmetic.Calls) : DivisionLimbQuotientNarrow.IterCmpPremise :=
  DivisionWordOrder.premise base.iterator (SignedSumAccumulator.reference core.cmp.OrdU64)

def CalculateStatement : Prop :=
  AggregateArithmetic.Calls → SignedSumAccumulatorSpec.freshVector = .ok SignedSumAccumulatorSpec.empty →
    ∀ {xs : Group}, xs.length ≤ 2 ^ 20 → (∀ x ∈ xs, Fits 76 (exactValue x)) →
    ∀ {last n}, DecimalMean.Prepared xs last n → ∀ (t : I32) {s : ℕ}, t.val = -(s : ℤ) →
      ∃ k r, fixed_division.mean_quotient.calculate last t n = .ok r ∧
        DecimalMean.Rounded (total xs) xs.length s k ∧
        DecimalMean.storedAt (total xs) xs.length s k (-(s : ℤ))
          (match r with | .Ok d => .Ok (.Wide d) | .Err e => .Err e)

theorem calculate : CalculateStatement := by
  intro base fresh xs size valid last n ready t s scale
  obtain ⟨groups, p⟩ := AggregateCalls.contracts (AggregateArithmetic.arithmetic base) fresh
  obtain ⟨k, r, call, rounded, stored⟩ :=
    DecimalMean.calculate groups p base.view (fourWords base) size valid ready t scale
  exact ⟨k, r, call, rounded, stored⟩

def EvenTermsStatement : Prop :=
  AggregateArithmetic.Calls →
  SignedSumAccumulatorSpec.freshVector = .ok SignedSumAccumulatorSpec.empty → Sorts sortBy →
  MedianPair.SelectionContracts → MedianPair.LeftMax → MedianOrder.EvenTerms

theorem even_terms : EvenTermsStatement := by
  intro base fresh sort selection leftMax
  obtain ⟨groups, p⟩ := AggregateCalls.contracts (AggregateArithmetic.arithmetic base) fresh
  exact MedianOrder.even_terms groups p base.view (fourWords base) sort selection leftMax

end Feelite.MeanFromWords

#print axioms Feelite.MeanFromWords.calculate
#print axioms Feelite.MeanFromWords.even_terms
