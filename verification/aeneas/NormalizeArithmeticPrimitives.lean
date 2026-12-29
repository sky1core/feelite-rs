import ArithmeticNormalizePadding
import PaddingRemoval
import NormalizeDivisionReference.NormalizeTerminal

namespace Feelite.NormalizeArithmeticContract
open Aeneas Aeneas.Std
open Feelite.NormalizeExtractedBridge (exactPrimitives)
open Feelite.DecimalNormalization

theorem primitiveContracts
    (trailing : @TrailingZerosContract exactPrimitives)
    (widen : @U32ToI128Contract exactPrimitives)
    (separate : @SeparateDivContractFor exactPrimitives 8)
    (inPlace : @InPlaceDivContractFor exactPrimitives 8)
    (search : @RPositionContractFor exactPrimitives 8)
    (map : ExactDecimalArithmeticPremises.MapOrPremise ExactDecimalArithmeticPremises.extractedMapOr)
    (localMul : ExactDecimalArithmeticPremises.CarryingMulAddPremise
      (@DecimalNormalizeExtract.core.num.U64.carrying_mul_add exactPrimitives))
    (localFirst : ExactDecimalArithmeticPremises.FirstMutPremise feelite_decnum.core.slice.Slice.first_mut) :
    @OuterContractsFor exactPrimitives 8 ∧ @ScaleModelContract exactPrimitives := by
  refine ⟨PaddingRemoval.outer trailing widen separate inPlace search map, ?_⟩
  intro a n
  obtain ⟨b, fits, run, range, value, _⟩ :=
    ExactArithmeticOperandScale.scale_correct localMul localFirst a n
  rw [Feelite.NormalizeExtractedBridge.scaleSame]
  exact ⟨b, fits, run, range, value⟩

theorem actualNormalization_withCasts
    (signed : NormalizeSignedCast)
    (unsigned : NormalizeUnsignedCast)
    (trailing : @TrailingZerosContract exactPrimitives)
    (widen : @U32ToI128Contract exactPrimitives)
    (separate : @SeparateDivContractFor exactPrimitives 8)
    (inPlace : @InPlaceDivContractFor exactPrimitives 8)
    (search : @RPositionContractFor exactPrimitives 8)
    (map : ExactDecimalArithmeticPremises.MapOrPremise ExactDecimalArithmeticPremises.extractedMapOr)
    (localMul : ExactDecimalArithmeticPremises.CarryingMulAddPremise
      (@DecimalNormalizeExtract.core.num.U64.carrying_mul_add exactPrimitives))
    (localFirst : ExactDecimalArithmeticPremises.FirstMutPremise feelite_decnum.core.slice.Slice.first_mut) :
    ExactDecimalArithmeticPremises.NormalizePremise ExactDecimalArithmeticPremises.normalizeWorkspace
      ExactDecimalArithmeticPremises.workspaceMagnitude ExactDecimalArithmeticPremises.WorkspaceDomain :=
  ArithmeticNormalizePadding.normalizeWorkspaceHoldsWithContracts signed unsigned
    (PaddingRemoval.outer trailing widen separate inPlace search map) localMul localFirst

section ExtractedStandardBodies

theorem actualNormalization_fromPrimitives
    (trailing : @TrailingZerosContract exactPrimitives)
    (widen : @U32ToI128Contract exactPrimitives)
    (separate : @SeparateDivContractFor exactPrimitives 8)
    (inPlace : @InPlaceDivContractFor exactPrimitives 8)
    (search : @RPositionContractFor exactPrimitives 8)
    (map : ExactDecimalArithmeticPremises.MapOrPremise ExactDecimalArithmeticPremises.extractedMapOr)
    (localMul : ExactDecimalArithmeticPremises.CarryingMulAddPremise
      (@DecimalNormalizeExtract.core.num.U64.carrying_mul_add exactPrimitives))
    (localFirst : ExactDecimalArithmeticPremises.FirstMutPremise feelite_decnum.core.slice.Slice.first_mut) :
    ExactDecimalArithmeticPremises.NormalizePremise ExactDecimalArithmeticPremises.normalizeWorkspace
      ExactDecimalArithmeticPremises.workspaceMagnitude ExactDecimalArithmeticPremises.WorkspaceDomain :=
  ArithmeticNormalizePadding.normalizeWorkspaceHolds
    (PaddingRemoval.outer trailing widen separate inPlace search map) localMul localFirst

#print axioms actualNormalization_fromPrimitives

end ExtractedStandardBodies

#print axioms actualNormalization_withCasts
end Feelite.NormalizeArithmeticContract
