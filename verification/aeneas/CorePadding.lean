import CoreWorld.PaddingRemoval
import CoreWorld.NormalizeWordDivision
import CoreWorld.NormalizeWordSearch
import CoreWorld.DivisionWordSearch
import WordDivisionTraversal

namespace Feelite.CorePadding

open Aeneas Aeneas.Std
open feelite.Feelite
open feelite.Feelite.NormalizeExtractedBridge (exactPrimitives)
open feelite.Feelite.DecimalNormalization (TrailingZerosContract U32ToI128Contract
  SeparateDivContractFor InPlaceDivContractFor)

theorem separate : @SeparateDivContractFor exactPrimitives 8 :=
  feelite.Feelite.WordDivisionModel.separate_of_traversal (ext := exactPrimitives) 8 rfl

theorem inPlace : @InPlaceDivContractFor exactPrimitives 8 :=
  feelite.Feelite.WordDivisionModel.normalizationWidth_of_correspondence (ext := exactPrimitives) 8
    _root_.Feelite.WordDivisionTraversal.agrees

theorem padding
    (trailing : @TrailingZerosContract exactPrimitives)
    (widen : @U32ToI128Contract exactPrimitives)
    (search : _root_.Feelite.SliceSearch.LastIndex DivisionWordSearch.find) :
    DecimalPadding.RemovesZeros ExactDecimalArithmeticSpec.coefficientValue
      feelite.feelite_decnum.decimal_factors.Uint256.remove_decimal_padding :=
  PaddingRemoval.padding (PaddingRemoval.outer trailing widen separate inPlace
    (@NormalizeWordSearch.premiseFor exactPrimitives search 8) ⟨rfl, fun _ _ => rfl⟩)

end Feelite.CorePadding

#print axioms Feelite.CorePadding.separate
#print axioms Feelite.CorePadding.inPlace
#print axioms Feelite.CorePadding.padding
