import ScaledRadicandSpec
import AggregateDecimalDownshiftPrefix
import AggregateDecimalExpansionExpand

namespace Feelite.ScaledRadicand

open ScaledRadicandSpec
open Aeneas.Std
open AggregateDecimalExpansionSpec (numerator)

theorem digits : DigitStatement := by
  intro drop stream q r d h remainderLt room
  obtain ⟨used, usedOk, trimmed⟩ := AggregateDecimalDownshift.used_correct drop q
  have takeLength := List.length_take_le' used.val q.val
  let u : Buffer := alloc.vec.Vec.from (q.val.take used.val) (takeLength.trans q.property)
  have slice : u.val = q.val.take used.val := alloc.vec.Vec.from_val ..
  have length : u.val.length ≤ q.val.length := by rw [slice]; exact takeLength
  have value : DivisionCorePremises.wordsValue u.val = DivisionCorePremises.wordsValue q.val :=
    slice.symm ▸ trimmed.value
  obtain ⟨v, t, expanded⟩ := AggregateDecimalExpansion.expand stream u r d h remainderLt
    (fun positive => (Nat.add_le_add_right length _).trans_lt (room positive))
  refine ⟨v, t, ⟨used, u, usedOk, trimmed, slice, expanded⟩,
    expanded.length.trans (Nat.add_le_add_right length _), ?_, expanded.bound⟩
  simpa only [numerator, value] using expanded.value

end Feelite.ScaledRadicand
