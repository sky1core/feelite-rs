import AggregateDivision
import DivisionWordOrder

namespace Feelite.AggregateArithmetic

open Aeneas Aeneas.Std
open feelite_decnum

structure Calls : Prop where
  mean : AggregateDivision.Calls
  carry : RadixCombineChecked.CarryWord core.num.U64.carrying_add
  borrow : RadixCombineChecked.BorrowWord core.num.U64.borrowing_sub
  intoIter : ∀ s : Slice U64,
    MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter s =
      core.slice.Slice.iter_mut s
  iterator : IteratorOrder.IteratorCmpPremise @feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default
  orderingEq : ∀ a b : Ordering,
    core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq a b = .ok (decide (a = b))
  view : MeanFinish.Scratch
  nonzero : SampleRatioCompose.NonZero

theorem arithmetic (c : Calls) : SampleRatioLeaves.Arithmetic :=
  ⟨AggregateDivision.contracts c.mean, c.carry, c.borrow, c.intoIter,
    DivisionWordOrder.equalWidth c.iterator (SignedSumAccumulator.reference core.cmp.OrdU64), c.orderingEq,
    c.view, c.nonzero⟩

end Feelite.AggregateArithmetic
