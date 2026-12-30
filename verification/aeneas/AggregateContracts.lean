import MeanFinish
import SignedTraversal

namespace Feelite.AggregateCalls

open Aeneas Aeneas.Std

theorem contracts (arithmetic : SampleRatioLeaves.Arithmetic)
    (fresh : SignedSumAccumulatorSpec.freshVector = .ok SignedSumAccumulatorSpec.empty) :
    SumGroupsSpec.Contracts ∧ MeanKernelSpec.Premises := by
  have c : MeanKernelSpec.Extracted := arithmetic.shared
  have operations := SignedTraversal.operations arithmetic fresh
  exact ⟨MeanGrouping.grouping c operations, MeanFinish.premises c⟩

end Feelite.AggregateCalls
