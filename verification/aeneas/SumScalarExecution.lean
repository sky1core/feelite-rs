import AggregateCallDispatch

namespace Feelite.SumScalarExecution

open Aeneas Aeneas.Std
open feelite.number (Number)
open feelite.feelite_decnum (DecimalScale)
open BandSplitExtract.eval.builtin_aggregate (SumPurpose)
open StackExtract.feelite_decnum.fixed_exact.sum
open StackExtract.eval.builtin_aggregate (aggregate_sum)

theorem aggregate_scalar
    {I : Type} (reader : core.iter.traits.iterator.Iterator I Number)
    (copy : core.clone.Clone I) (numbers cloned : I) (count : Usize)
    (purpose : SumPurpose) (scale : DecimalScale) (total : NarrowSum)
    (cloneRun : copy.clone numbers = .ok cloned)
    {ops}
    (mapRun : StackExtract.core.iter.traits.iterator.Iterator.map.default reader
      (aggregate_sum.closure.Insts.CoreOpsFunctionFnMutTupleShared0NumberExactDecimalRef reader copy)
      cloned () = .ok ops)
    (run : sum_by_width
      (StackExtract.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator reader
        (aggregate_sum.closure.Insts.CoreOpsFunctionFnMutTupleShared0NumberExactDecimalRef reader copy))
      (StackExtract.core.iter.adapters.map.Map.Insts.CoreCloneClone copy
        (aggregate_sum.closure.Insts.CoreCloneClone reader copy)) ops = .ok (.Scalar total)) :
    aggregate_sum reader copy count numbers purpose scale =
      match purpose with
      | .Exact => NarrowSum.exact total
      | .Rounded divisor => NarrowSum.rounded total divisor scale := by
  simp only [aggregate_sum, cloneRun, mapRun, run, Std.bind_ok]
  rfl

def Selected {I : Type} (reader : core.iter.traits.iterator.Iterator I Number)
    (copy : core.clone.Clone I) (numbers : I) (total : NarrowSum) : Prop :=
  ∃ cloned ops, copy.clone numbers = .ok cloned ∧
    StackExtract.core.iter.traits.iterator.Iterator.map.default reader
      (aggregate_sum.closure.Insts.CoreOpsFunctionFnMutTupleShared0NumberExactDecimalRef reader copy)
      cloned () = .ok ops ∧
    sum_by_width
      (StackExtract.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator reader
        (aggregate_sum.closure.Insts.CoreOpsFunctionFnMutTupleShared0NumberExactDecimalRef reader copy))
      (StackExtract.core.iter.adapters.map.Map.Insts.CoreCloneClone copy
        (aggregate_sum.closure.Insts.CoreCloneClone reader copy)) ops = .ok (.Scalar total)

theorem aggregate_selected {I : Type} {reader : core.iter.traits.iterator.Iterator I Number}
    {copy : core.clone.Clone I} {numbers : I} {total : NarrowSum}
    (selected : Selected reader copy numbers total) (count : Usize)
    (purpose : SumPurpose) (scale : DecimalScale) :
    aggregate_sum reader copy count numbers purpose scale =
      match purpose with
      | .Exact => NarrowSum.exact total
      | .Rounded divisor => NarrowSum.rounded total divisor scale := by
  obtain ⟨cloned, ops, copied, mapped, scalar⟩ := selected
  exact aggregate_scalar reader copy numbers cloned count purpose scale total copied mapped scalar

end Feelite.SumScalarExecution
