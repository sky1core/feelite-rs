import NormalizeWideContract

namespace Feelite.DecimalNormalization

open Aeneas Aeneas.Std
open Feelite.DivisionCorePremises
open Feelite.NormalizeExtractedBridge (exactPrimitives)
open feelite.Feelite.ExactComparisonPremiseModels (IntrinsicPremise FirstMutPremise)

theorem normalize_words_model_full
    (trailing : @TrailingZerosContract exactPrimitives)
    (search : SliceSearch.LastIndex (@NormalizeWordSearch.find exactPrimitives))
    (multiply : IntrinsicPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise.{0} feelite_decnum.core.slice.Slice.first_mut)
    (view : ∀ words : alloc.vec.Vec U64, ∃ back,
      feelite_decnum.alloc.vec.Vec.as_mut_slice alloc.alloc.Global words = .ok (words.slice, back)) :
    ∀ (words : alloc.vec.Vec U64) (used : Usize) (exp : I128) (negative : Bool),
      used.val ≤ words.val.length → NonzeroEnd (words.val.take used.val) →
      DistanceFits exp.val → NormalizeWordsObservation words used exp negative := by
  intro words used exp negative inside trim domain
  exact normalize_words_observes trailing search multiply first words used view inside trim exp negative domain

#print axioms normalize_words_model_full
end Feelite.DecimalNormalization
