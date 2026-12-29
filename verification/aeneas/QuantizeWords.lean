import QuantizeExtractedWords.QuantizeExtractedWordProof
import TrailingZeroQuantize

namespace Feelite.QuantizeWords

open Aeneas Aeneas.Std
open DecimalQuantizationPremises
open feelite_decnum

abbrev Search := SliceSearch.LastIndex QuantizeWordSearch.find
abbrev U32ToI64 := FromU32Premise I64.Insts.CoreConvertFromU32.from
abbrev U32ToI128 := U32ToI128Contract I128.Insts.CoreConvertFromU32.from
abbrev U64ToI128 := U64ToI128Contract I128.Insts.CoreConvertFromU64.from
abbrev TrailingZeros := TrailingZerosContract core.num.U64.trailing_zeros

def Statement : Prop :=
  Search → U32ToI64 → U32ToI128 → U64ToI128 → TrailingZeros →
  DecimalQuantizationSpec.Target DecimalQuantizationSpec.run

theorem word : DivWordPremise div_word.div_word_in_place :=
  QuantizeExtractedWordProof.divWord

theorem contracts
    (search : Search) (fromU32 : U32ToI64) (u32ToI128 : U32ToI128)
    (u64ToI128 : U64ToI128) (trailingZeros : TrailingZeros) :
    Contracts :=
  QuantizeExtractedWordProof.complete
    ⟨QuantizeWordSearch.premise search, fromU32,
      TrailingZeroQuantize.stripPadding128 trailingZeros,
      TrailingZeroQuantize.stripPadding256 trailingZeros search u32ToI128 u64ToI128⟩

theorem quantize : Statement := by
  intro search fromU32 u32ToI128 u64ToI128 trailingZeros
  exact quantizeFixed_holds (contracts search fromU32 u32ToI128 u64ToI128 trailingZeros)

end Feelite.QuantizeWords

#print axioms Feelite.QuantizeWords.word
#print axioms Feelite.QuantizeWords.contracts
#print axioms Feelite.QuantizeWords.quantize
