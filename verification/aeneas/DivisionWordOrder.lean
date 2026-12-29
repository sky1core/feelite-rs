import DivisionCorePremises
import IteratorOrder
import Batteries.Tactic.OpenPrivate

namespace Feelite.DivisionWordOrder

open Aeneas Aeneas.Std
open private extractedIterCmp from DivisionCorePremises

theorem equalWidth
    (iterator : Feelite.IteratorOrder.IteratorCmpPremise
      @feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default)
    (reference : Feelite.IteratorOrder.ReferenceOrdAt @feelite_decnum.Shared0A.Insts.CoreCmpOrd.cmp
      core.cmp.OrdU64) :
    ∀ (a b : DivisionCorePremises.WordIter), a.i = 0 → b.i = 0 → a.slice.val.length = b.slice.val.length →
      extractedIterCmp ⟨a⟩ ⟨b⟩ = DivisionCorePremises.cmpRevWords ⟨a⟩ ⟨b⟩ :=
  Feelite.IteratorOrder.reversedWordsValue @feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default
    iterator (feelite_decnum.core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator
      (feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U64))
    (fun _ => rfl) (feelite_decnum.Shared0A.Insts.CoreCmpOrd core.cmp.OrdU64) reference

theorem premise
    (iterator : Feelite.IteratorOrder.IteratorCmpPremise
      @feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default)
    (reference : Feelite.IteratorOrder.ReferenceOrdAt @feelite_decnum.Shared0A.Insts.CoreCmpOrd.cmp
      core.cmp.OrdU64) :
    ∀ (a b : DivisionCorePremises.WordIter), a.i = 0 → b.i = 0 →
      a.slice.val.length = 4 → b.slice.val.length = 4 →
        extractedIterCmp ⟨a⟩ ⟨b⟩ = DivisionCorePremises.cmpRevWords ⟨a⟩ ⟨b⟩ :=
  fun left right leftStart rightStart leftWidth rightWidth =>
    equalWidth iterator reference left right leftStart rightStart (leftWidth.trans rightWidth.symm)

end Feelite.DivisionWordOrder

#print axioms Feelite.DivisionWordOrder.equalWidth
#print axioms Feelite.DivisionWordOrder.premise
