import BoundaryDigits
import ExactArithmeticStd

namespace Feelite.ExactOperators

open Aeneas Aeneas.Std

section
open feelite.Feelite.ExactDecimalArithmeticPremises

structure CoreStd : Prop where
  absolute : UnsignedAbsPremise feelite.core.num.I128.unsigned_abs
  first : WorkspaceFirstMutPremise feelite.core.slice.Slice.first_mut
  add : feelite.Feelite.RadixCombineChecked.CarryWord feelite.core.num.U64.carrying_add
  subtract : feelite.Feelite.RadixCombineChecked.BorrowWord feelite.core.num.U64.borrowing_sub
  multiply : feelite.feelite_decnum.MulCarryContract

end

structure Calls : Prop where
  std : CoreStd
  digits : DecimalClassificationProved.Calls

private theorem signed_cast : @feelite.Feelite.DecimalNormalization.I128ToI64Contract
    feelite.Feelite.NormalizeExtractedBridge.exactPrimitives := by
  intro e
  obtain ⟨ok, refused⟩ := ExactArithmeticStd.toI64 e
  exact ⟨ok, fun h => ⟨(), refused h⟩⟩

private theorem unsigned_cast : @feelite.Feelite.DecimalNormalization.I128ToU64Contract
    feelite.Feelite.NormalizeExtractedBridge.exactPrimitives :=
  fun e lo hi => (ExactArithmeticStd.toU64 e).1 ⟨lo,hi⟩

theorem core (std : CoreStd)
    (iterator : IteratorOrder.IteratorCmpPremise @feelite.core.iter.traits.iterator.Iterator.cmp.default)
    (reference : IteratorOrder.ReferenceOrdAt @feelite.Shared0A.Insts.CoreCmpOrd.cmp core.cmp.OrdU64)
    (search : SliceSearch.LastIndex feelite.Feelite.DivisionWordSearch.find)
    (widen : PublicClassificationPremises.WideningPremise feelite.I128.Insts.CoreConvertFromU32.from)
    (trailing : @feelite.Feelite.DecimalNormalization.TrailingZerosContract
      feelite.Feelite.NormalizeExtractedBridge.exactPrimitives) :
    feelite.Feelite.ExactDecimalArithmeticPremises.Contracts :=
  BoundaryDigits.ArithmeticPremises.contracts
    ⟨widen,std.absolute,std.first,std.add,std.subtract,std.multiply,trailing,signed_cast,unsigned_cast⟩
      iterator reference search

theorem Calls.contracts (c : Calls) : feelite.Feelite.ExactDecimalArithmeticPremises.Contracts :=
  core c.std c.digits.iteratorCmp c.digits.referenceOrd c.digits.search c.digits.widening c.digits.trailing

end Feelite.ExactOperators

#print axioms Feelite.ExactOperators.core
#print axioms Feelite.ExactOperators.Calls.contracts
