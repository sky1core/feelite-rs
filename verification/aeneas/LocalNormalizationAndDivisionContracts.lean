import NormalizeExternalScale
import NormalizeWideExternalModel

namespace Feelite.DecimalNormalizeModel

open Aeneas Aeneas.Std
open Feelite.DecimalNormalization
open Feelite.DivisionSpec

set_option linter.concreteInstances false

theorem scale : @ScaleModelContract externalModel := by
  intro c n
  obtain ⟨out, fits, run, criterion, exactValue, _⟩ :=
    @Feelite.NormalizeExternalScale.scale_correct externalModel multiplyModel firstElementModel c n
  exact ⟨out, fits, run,
    by simpa only [← Feelite.DivisionProof.coefficient_words] using criterion,
    by simpa only [← Feelite.DivisionProof.coefficient_words] using exactValue⟩

structure LocalNormalizationAndDivisionContracts (ext : DecimalNormalizeExtract.ExternalFunctions) : Prop where
  trailing : @TrailingZerosContract ext
  separate : ∀ W, @SeparateDivContractFor ext W
  inPlace : ∀ W, @InPlaceDivContractFor ext W
  search : ∀ W, @RPositionContractFor ext W
  mapOr : ∀ W, @LocalMapOrContractFor ext W
  fromU32 : @U32ToI128Contract ext
  toI64 : @I128ToI64Contract ext
  toU64 : @I128ToU64Contract ext
  scale : @ScaleModelContract ext
  euclidean : ∀ (s : Slice U64) (d : U64), 0 < d.val →
    ∃ r q, ext.divideInPlace s d = .ok (r, q) ∧ q.val.length = s.val.length ∧
      DivisionCorePremises.wordsValue s.val = DivisionCorePremises.wordsValue q.val * d.val + r.val ∧ r.val < d.val

theorem modelContracts : LocalNormalizationAndDivisionContracts externalModel :=
  ⟨trailing, separate, inPlace, search, mapOr, fromU32, toI64, toU64,
    scale, allPositiveInPlace⟩

theorem jointlySatisfiable : ∃ ext, LocalNormalizationAndDivisionContracts ext :=
  ⟨externalModel, modelContracts⟩

#print axioms scale
#print axioms modelContracts
#print axioms jointlySatisfiable

end Feelite.DecimalNormalizeModel
