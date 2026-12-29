import ModuloExtractedWords.ModuloExtractedWordProof
import ModuloWordSearch
import ModuloWordOrder

namespace Feelite.ModuloWords

open Aeneas Aeneas.Std
open DecimalModuloPremises
open RadixCombineChecked (BorrowWord)
open DecimalNormalization (TrailingZerosContract)
open ModuloExtractedWordProof (RemainingPremises)
open ModuloPadding (primitives)
open feelite_decnum

theorem reference : IteratorOrder.ReferenceOrdPremise @feelite_decnum.Shared0A.Insts.CoreCmpOrd.cmp :=
  fun _ _ _ => rfl

theorem premises (mac : MulCarryContract) (first : FirstMutPremise core.slice.Slice.first_mut)
    (compare : IteratorOrder.IteratorCmpPremise @feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default)
    (search : SliceSearch.LastIndex ModuloWordSearch.find)
    (borrow : BorrowWord core.num.U64.borrowing_sub) (zeros : @TrailingZerosContract primitives)
    (toI64 : I128ToI64Contract primitives.toI64) :
    RemainingPremises :=
  ⟨mac, first, ModuloWordOrder.premise compare (reference core.cmp.OrdU64), ModuloWordSearch.premise search,
    zeros, borrow, toI64⟩

end Feelite.ModuloWords
