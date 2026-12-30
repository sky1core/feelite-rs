import MeanQuotientSpec
import ScaledRadicandDivision
import AggregateDecimalDownshiftPrefix
import ScaledRadicandJoin

namespace Feelite.MeanQuotient

open MeanQuotientSpec
open Aeneas.Std
open DivisionCorePremises (wordsValue)
open AggregateDecimalExpansionSpec (numerator)

theorem start_positive : PositiveStartStatement := by
  intro drop s d positive
  obtain ⟨q, r, division, _⟩ := ScaledRadicand.division_positive s d positive
  obtain ⟨used, usedOk, trimmed⟩ := AggregateDecimalDownshift.used_correct drop q
  have takeLength := List.length_take_le' used.val q.val
  let w : ScaledRadicandSpec.Buffer := alloc.vec.Vec.from (q.val.take used.val) (takeLength.trans q.property)
  have slice : w.val = q.val.take used.val := alloc.vec.Vec.from_val ..
  have length : w.val.length ≤ q.val.length := slice.symm ▸ takeLength
  have value : wordsValue w.val = wordsValue q.val := slice.symm ▸ trimmed.value
  refine ⟨w, r, ⟨q, used, division, usedOk, trimmed, slice⟩,
    length.trans_eq division.pair.length, ?_, division.pair.bound⟩
  simpa only [numerator, value] using division.pair.value

theorem start : StartStatement :=
  fun drop _ => start_positive drop

theorem start_steps : StartStepsStatement := by
  intro s d w r start
  obtain ⟨q, used, result, run, trimmed, data⟩ := start.run
  exact ⟨q, used, result.pair, ScaledRadicand.division_run result, run, trimmed, data⟩

theorem satisfiable : Satisfiable := by
  obtain ⟨⟨_, store, divide, _, storeContracts, drop, position, mapOr⟩, mul, mulContract⟩ :=
    ScaledRadicand.satisfiable
  refine ⟨store, divide, mul, storeContracts, ?_, mulContract⟩
  rw [← position, ← mapOr]
  exact drop

end Feelite.MeanQuotient
