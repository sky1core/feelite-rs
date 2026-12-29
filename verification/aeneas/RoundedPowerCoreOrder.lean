import RoundedPowerExtractedSpec
import SignedSumAccumulatorLex

namespace Feelite.RoundedPowerCoreOrder

open Aeneas Aeneas.Std
open RoundedPowerExtracted (CoreOrder copyWithin)

/-- The fields of `CoreOrder` other than the digit comparison. -/
structure Calls : Prop where
  isLt : ∀ o, feelite_decnum.core.cmp.Ordering.is_lt o = .ok (decide (o = .lt))
  isGt : ∀ o, feelite_decnum.core.cmp.Ordering.is_gt o = .ok (decide (o = .gt))
  isEq : ∀ o, feelite_decnum.core.cmp.Ordering.is_eq o = .ok (decide (o = .eq))
  thenWith : ∀ {F : Type} (inst : core.ops.function.FnOnce F Unit Ordering) (o : Ordering)
    (f : F), feelite_decnum.core.cmp.Ordering.then_with inst o f =
      if o = .eq then inst.call_once f () else .ok o
  copy : ∀ (s : Slice U8) (count dest : Usize), dest.val + count.val ≤ s.val.length →
    ∃ out, copyWithin s { «end» := count } dest = .ok out ∧
      out.val = s.val.take dest.val ++ s.val.take count.val ++ s.val.drop (dest.val + count.val)

theorem order (calls : Calls)
    (iterator : IteratorOrder.IteratorCmpPremise
      @feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default) : CoreOrder where
  isLt := calls.isLt
  isGt := calls.isGt
  isEq := calls.isEq
  thenWith := calls.thenWith
  cmp a b _ :=
    IteratorOrder.reversedLex @feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default iterator _
      (fun _ => rfl) (feelite_decnum.Shared0A.Insts.CoreCmpOrd core.cmp.OrdU8)
      (key := fun x y => compare x.val y.val) (fun x y => (SignedSumAccumulator.reference core.cmp.OrdU8 x y).trans rfl)
      a b
  copy := calls.copy

end Feelite.RoundedPowerCoreOrder

#print axioms Feelite.RoundedPowerCoreOrder.order
