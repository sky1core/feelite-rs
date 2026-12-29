import NormalizeDivisionReference.TrailingZeroPadding
import NormalizeDivisionReference.NormalizeTrimLink
import NormalizeExtractedBridge
import ExactDecimalArithmeticPremises

namespace Feelite.PaddingRemoval
open Aeneas Aeneas.Std
open Feelite.NormalizeExtractedBridge
open Feelite.DecimalNormalization

private theorem localMap (map : ExactDecimalArithmeticPremises.MapOrPremise ExactDecimalArithmeticPremises.extractedMapOr) :
    @LocalMapOrContractFor exactPrimitives 8 := by
  exact map

theorem outer
    (trailing : @DecimalNormalization.TrailingZerosContract exactPrimitives)
    (widen : @DecimalNormalization.U32ToI128Contract exactPrimitives)
    (separate : @SeparateDivContractFor exactPrimitives 8)
    (inPlace : @InPlaceDivContractFor exactPrimitives 8)
    (search : @RPositionContractFor exactPrimitives 8)
    (map : ExactDecimalArithmeticPremises.MapOrPremise ExactDecimalArithmeticPremises.extractedMapOr) : @OuterContractsFor exactPrimitives 8 :=
  @DecimalNormalization.OuterContractsFor.mk exactPrimitives 8 trailing widen separate inPlace
    (@trim_contract_of_search exactPrimitives 8 search (localMap map))

theorem padding (outer : @OuterContractsFor exactPrimitives 8) :
    DecimalPadding.RemovesZeros ExactDecimalArithmeticSpec.coefficientValue
      feelite_decnum.decimal_factors.Uint256.remove_decimal_padding := by
  intro a limit
  rw [← removeDecimalPaddingSame]
  exact @TrailingZeros.remove_decimal_padding_correct exactPrimitives 8 (by decide) outer a limit

#print axioms outer
#print axioms padding
end Feelite.PaddingRemoval
