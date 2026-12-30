import NormalizeInstances
import LocalNormalizationAndDivisionContracts
import AggregateDigitStreamAppend

namespace Feelite.NormalizeFromLeaves

open Aeneas Aeneas.Std
open DecimalNormalizeModel (externalModel modelContracts)
open DivisionCorePremises (WordIter wordsValue rPositionModel)
open private extractedRPosition from DivisionCorePremises
open private widenRemoved from NormalizeInstances
open DecimalNormalization (TrailingZerosContract SeparateDivContractFor)
open feelite.Feelite.ExactComparisonPremiseModels (FirstMutPremise)

structure LeavesFor (ext : DecimalNormalizeExtract.ExternalFunctions)
    (searchFn : WordIter → Aeneas.Std.Result (Option Usize × WordIter))
    (multiplyFn : AggregateDigitStreamSpec.MulAddFn)
    (divideFn : DivisionCorePremises.DivWordFn)
    (firstMutFn : ∀ {T : Type}, Slice T →
      Aeneas.Std.Result (Option T × (Option T → Slice T))) : Prop where
  search : ∀ it : WordIter, it.i = 0 →
    ∀ i rest₀, rPositionModel it = .ok (i, rest₀) → ∃ rest, searchFn it = .ok (i, rest)
  multiply : AggregateDigitStreamSpec.MulAdd multiplyFn
  zeros : @TrailingZerosContract ext
  divide : ∀ (words : Slice U64) (d : U64), 0 < d.val →
    ∃ r q, divideFn words d = .ok (r, q) ∧
      q.val.length = words.val.length ∧
      wordsValue words.val = wordsValue q.val * d.val + r.val ∧ r.val < d.val
  separate : ∀ W, @SeparateDivContractFor ext W
  firstMut : FirstMutPremise.{0} firstMutFn

open NormalizeExtractedBridge DecimalNormalization
open feelite_decnum

abbrev Leaves : Prop :=
  LeavesFor exactPrimitives extractedRPosition core.num.U64.carrying_mul_add
    div_word.div_word_in_place feelite_decnum.core.slice.Slice.first_mut

theorem jointlySatisfiableWithView :
    ∃ ext search multiply divide firstMut, LeavesFor ext search multiply divide firstMut ∧
      ∀ words : alloc.vec.Vec U64, ∃ back,
        ext.vecAsMutSlice alloc.alloc.Global words = .ok (words.slice, back) := by
  obtain ⟨multiply, hmul⟩ := AggregateDigitStream.satisfiable
  exact ⟨externalModel, rPositionModel, multiply, externalModel.divideInPlace, externalModel.firstMut, {
    search := fun _ _ _ rest h => ⟨rest, h⟩
    multiply := hmul
    zeros := modelContracts.trailing
    divide := modelContracts.euclidean
    separate := modelContracts.separate
    firstMut := DecimalNormalizeModel.firstElementModel
  }, fun words => ⟨_, rfl⟩⟩

theorem jointlySatisfiable :
    ∃ ext search multiply divide firstMut, LeavesFor ext search multiply divide firstMut := by
  obtain ⟨ext, search, multiply, divide, firstMut, leaves, _⟩ := jointlySatisfiableWithView
  exact ⟨ext, search, multiply, divide, firstMut, leaves⟩

theorem padding
    (search : ∀ it : WordIter, it.i = 0 →
      ∀ i rest₀, rPositionModel it = .ok (i, rest₀) → ∃ rest, extractedRPosition it = .ok (i, rest))
    (zeros : @TrailingZerosContract exactPrimitives) :
    DivisionCorePremises.PaddingPremise decimal_factors.Uint256.remove_decimal_padding := by
  let : DecimalNormalizeExtract.ExternalFunctions := exactPrimitives
  have last : @RPositionContractFor exactPrimitives 4 :=
    fun it start _ => search it start
  have outer : @OuterContractsFor exactPrimitives 4 :=
    ⟨zeros, widenRemoved,
      WordDivisionModel.separate_of_traversal 4 rfl,
      WordDivisionModel.normalizationWidth_of_correspondence 4 WordDivisionTraversal.agrees,
      trim_contract_of_search last ⟨rfl, fun _ _ => rfl⟩⟩
  intro a limit
  rw [← removeDecimalPaddingSame]
  exact TrailingZeros.remove_decimal_padding_correct le_rfl outer a limit

#print axioms jointlySatisfiable
#print axioms jointlySatisfiableWithView

end Feelite.NormalizeFromLeaves
