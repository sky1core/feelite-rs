import ExactDecimalArithmeticPremises
import IteratorOrder

namespace Feelite.ArithmeticWordOrder

open Aeneas Aeneas.Std

theorem premise
    (iterator : Feelite.IteratorOrder.IteratorCmpPremise
      @feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default)
    (reference : Feelite.IteratorOrder.ReferenceOrdAt @feelite_decnum.Shared0A.Insts.CoreCmpOrd.cmp
      core.cmp.OrdU64) :
    ExactDecimalArithmeticPremises.IterCmpPremise ExactDecimalArithmeticPremises.extractedIterCmp :=
  fun left right leftStart rightStart leftWidth rightWidth =>
    Feelite.IteratorOrder.reversedWordsValue @feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default
      iterator (feelite_decnum.core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator
        (feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U64))
      (fun _ => rfl) (feelite_decnum.Shared0A.Insts.CoreCmpOrd core.cmp.OrdU64)
      reference left right leftStart rightStart (leftWidth.trans rightWidth.symm)

end Feelite.ArithmeticWordOrder

#print axioms Feelite.ArithmeticWordOrder.premise
