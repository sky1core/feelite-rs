import MeanQuotientSpec
import AggregateDecimalDownshiftProof
import AggregateDecimalExpansionCarry

namespace Feelite.MeanQuotient

open MeanQuotientSpec
open Aeneas.Std

theorem down : DownStatement := by
  intro contracts w r d p remainderLt positive room
  obtain ⟨dropped, q, side, inc, discardRun, output, midpointRun, roundRun, nearest⟩ :=
    AggregateDecimalDownshift.statement contracts w.slice p d r positive remainderLt
  have takeLength := List.length_take_le' dropped.used.val q.val
  let v : ScaledRadicandSpec.Buffer := alloc.vec.Vec.from (q.val.take dropped.used.val)
    (takeLength.trans q.property)
  have data : v.val = q.val.take dropped.used.val := alloc.vec.Vec.from_val ..
  have length : v.val.length ≤ w.val.length := by
    rw [data]
    exact takeLength.trans output.1.le
  obtain ⟨out, applied, value, size⟩ := AggregateDecimalExpansion.carry v inc (length.trans_lt room)
  refine ⟨out, ⟨dropped, q, side, inc, v, discardRun, output, data, midpointRun, ?_, applied⟩,
    size.trans (Nat.add_le_add_right length 1), ?_⟩
  · rw [data]
    exact roundRun
  · rw [value, data]
    exact nearest

end Feelite.MeanQuotient
