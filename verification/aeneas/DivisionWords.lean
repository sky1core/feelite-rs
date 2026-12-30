import DivisionPremiseWitness
import WordDivisionContracts
import DivisionWordSearch
import NormalizeWordSearch
import SignedSumAccumulatorLex

namespace Feelite.DivisionWords

open Aeneas Aeneas.Std
open DivisionCorePremises
open NormalizeExtractedBridge
open WordDivisionModel

theorem word : DivWordPremise extracted.divWord := by
  change DivWordPremise WordDivisionInPlace.div_word.div_word_in_place
  exact division_of_correspondence WordDivisionTraversal.agrees

theorem inPlace : @DecimalNormalization.InPlaceDivContractFor exactPrimitives 8 :=
  normalizationWidth_of_correspondence (ext := exactPrimitives) 8 WordDivisionTraversal.agrees

theorem separate : @DecimalNormalization.SeparateDivContractFor exactPrimitives 8 :=
  separate_of_traversal (ext := exactPrimitives) 8 rfl

open RadixCombineChecked (BorrowWord)
open NormalizeExchange (Swap Exchanges)
open feelite.Feelite.ExactComparisonPremiseModels (FirstMutPremise)
open DivisionExtractedWordProof (WordsView WordsNormalizePremise)

def Statement : Prop :=
  ∀ swap : Swap, Exchanges swap →
  (∀ x factor carry, ∃ low high, extracted.carryingMulAdd x factor carry 0#u64 =
    .ok (low, high) ∧ low.val + high.val * DivisionCorePremises.radix = x.val * factor.val + carry.val) →
  (∀ base exp, base.val ^ exp.val < DivisionCorePremises.radix →
    ∃ y, extracted.pow base exp = .ok y ∧ y.val = base.val ^ exp.val) →
  (∀ x : U64, ∃ b, extracted.bitWidth64 x = .ok b ∧
    b.val = if x.val = 0 then 0 else Nat.log 2 x.val + 1) →
  (∀ x, ∃ z, extracted.trailingZeros64 x = .ok z ∧ TrailingZeros 64 x.val z.val) →
  (∀ x, ∃ z, extracted.trailingZeros128 x = .ok z ∧ TrailingZeros 128 x.val z.val) →
  (∀ x n, ∃ y, extracted.wrappingPow64 x n = .ok y ∧ y.val = x.val ^ n.val % 2 ^ 64) →
  (∀ x n, ∃ y, extracted.wrappingPow128 x n = .ok y ∧ y.val = x.val ^ n.val % 2 ^ 128) →
  IteratorOrder.IteratorCmpPremise @feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default →
  extracted.fromResidual none = .ok none →
  BorrowWord feelite_decnum.core.num.U64.borrowing_sub →
  FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut →
  SliceSearch.LastIndex DivisionWordSearch.find →
  let f := @feelite_decnum.WithExchange.fixed_division.wide.divide_fixed ⟨swap⟩
  ((WordsView → WordsNormalizePremise (@feelite_decnum.WithExchange.fixed_exact.normalized.normalize_words ⟨swap⟩)) ∧
    NormalizePremise (fun n => n.val) extracted.normalize64 ∧
    NormalizePremise (fun n => n.val) extracted.normalize128 ∧
    NormalizePremise DivisionSpec.coefficientValue extracted.normalize) ∧
  f = feelite_decnum.fixed_division.wide.divide_fixed ∧
  DivisionProof.divisionWithRoundingRange (DivisionSpec.withOperands f) ∧
  DivisionSpec.CohortTarget (DivisionSpec.withOperands f) ∧
  DivisionSpecIndependent.TargetFor (DivisionSpec.withOperands f)

theorem divide : Statement := by
  intro swap exchange mac pow width zeros64 zeros128 wrapping64 wrapping128 cmp residual borrow first search
  obtain ⟨normalize, same, result⟩ :=
    DivisionExtractedWordProof.divide_with_exchange swap exchange
      { carryingMulAdd := mac
        pow := pow
        bitWidth64 := width
        trailingZeros64 := zeros64
        trailingZeros128 := zeros128
        wrappingPow64 := wrapping64
        wrappingPow128 := wrapping128
        iterCmp := DivisionWordOrder.premise cmp (SignedSumAccumulator.reference core.cmp.OrdU64)
        fromResidual := residual
        borrow := borrow
        first := first
        search := search }
  dsimp only
  refine ⟨normalize, same, ?_⟩
  rw [same]
  exact result

def DivideFixedStatement : Prop :=
  (∀ x factor carry, ∃ low high, extracted.carryingMulAdd x factor carry 0#u64 =
    .ok (low, high) ∧ low.val + high.val * DivisionCorePremises.radix = x.val * factor.val + carry.val) →
  (∀ base exp, base.val ^ exp.val < DivisionCorePremises.radix →
    ∃ y, extracted.pow base exp = .ok y ∧ y.val = base.val ^ exp.val) →
  (∀ x : U64, ∃ b, extracted.bitWidth64 x = .ok b ∧
    b.val = if x.val = 0 then 0 else Nat.log 2 x.val + 1) →
  (∀ x, ∃ z, extracted.trailingZeros64 x = .ok z ∧ TrailingZeros 64 x.val z.val) →
  (∀ x, ∃ z, extracted.trailingZeros128 x = .ok z ∧ TrailingZeros 128 x.val z.val) →
  (∀ x n, ∃ y, extracted.wrappingPow64 x n = .ok y ∧ y.val = x.val ^ n.val % 2 ^ 64) →
  (∀ x n, ∃ y, extracted.wrappingPow128 x n = .ok y ∧ y.val = x.val ^ n.val % 2 ^ 128) →
  IteratorOrder.IteratorCmpPremise @feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default →
  extracted.fromResidual none = .ok none →
  BorrowWord feelite_decnum.core.num.U64.borrowing_sub →
  FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut →
  SliceSearch.LastIndex DivisionWordSearch.find →
  let f := DivisionSpec.withOperands feelite_decnum.fixed_division.wide.divide_fixed
  DivisionProof.divisionWithRoundingRange f ∧ DivisionSpec.CohortTarget f ∧ DivisionSpecIndependent.TargetFor f

theorem divideFixed : DivideFixedStatement := by
  intro mac pow width zeros64 zeros128 wrapping64 wrapping128 cmp residual borrow first search
  obtain ⟨swap, exchange⟩ := NormalizeExchange.available
  obtain ⟨-, same, result⟩ :=
    divide swap exchange mac pow width zeros64 zeros128 wrapping64 wrapping128 cmp residual borrow first search
  rwa [same] at result

end Feelite.DivisionWords

#print axioms Feelite.DivisionWords.word
#print axioms Feelite.DivisionWords.inPlace
#print axioms Feelite.DivisionWords.separate
#print axioms Feelite.DivisionWords.divide
#print axioms Feelite.DivisionWords.divideFixed
