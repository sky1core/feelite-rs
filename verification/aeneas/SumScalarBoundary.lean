import SumScalarFinish
import BoundaryDigits
import BoundaryFinalStatementTypes
import Batteries.Tactic.OpenPrivate
import LimbDigitCount

namespace Feelite.SumScalarBoundary

open Aeneas Aeneas.Std
open feelite.number (Number)
open feelite.feelite_decnum (DecimalScale)
open StackExtract.feelite_decnum.fixed_exact.sum (NarrowSum)
open StackExtract.eval.builtin_aggregate (aggregate_sum)
open SumScalarFinish (Divisor RoundedResult)
open private number_search from BoundaryFinalStatementTypes

theorem aggregate_rounded {I : Type}
    {reader : core.iter.traits.iterator.Iterator I Number}
    {copy : core.clone.Clone I} {numbers : I} {total : NarrowSum}
    (selected : SumScalarExecution.Selected reader copy numbers total) (count : Usize)
    (library : BoundaryDigits.DivisionPremises)
    (iteratorCmp : IteratorOrder.IteratorCmpPremise @feelite.core.iter.traits.iterator.Iterator.cmp.default)
    (referenceOrd : IteratorOrder.ReferenceOrdAt @feelite.Shared0A.Insts.CoreCmpOrd.cmp core.cmp.OrdU64)
    (search : BoundaryFinalStatementTypes.OperandSearch)
    (bitWidth : LimbDigitCount.BitWidth feelite.core.num.U64.bit_width)
    (divisor : Divisor) (scale : DecimalScale) (word : U64)
    (get : feelite_decnum.core.num.nonzero.NonZero.get
      feelite_decnum.U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner divisor = .ok word)
    (positive : 0 < word.val) (scaleBound : scale.val ≤ 38) :
    ∃ r, aggregate_sum reader copy count numbers (.Rounded divisor) scale =
      .ok r ∧ RoundedResult (SumByWidth.value total / word.val) scale r :=
  SumScalarFinish.aggregate_rounded selected count
    (library.contracts iteratorCmp referenceOrd search bitWidth) (number_search search)
    divisor scale word get positive scaleBound

end Feelite.SumScalarBoundary
