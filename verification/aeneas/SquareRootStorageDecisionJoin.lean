import SquareRootStorageDecisionSpec
import SquareRootMidpointProof

namespace Feelite.SquareRootStorageDecision

open Aeneas Aeneas.Std
open SquareRootStorageDecisionSpec

theorem composed (geometry : GeometryStatement) (rounding : RoundingStatement)
    (space : SpaceStatement) (storage : StorageStatement) : Statement := by
  intro contracts input root rem trial initial width spare d r b k t sticky parts c i j
    e a den n fine relation domain
  obtain ⟨out, used, run, correct, count, ready, direct⟩ :=
    SquareRootMidpoint.statement contracts.1 input root rem trial initial width d r b k t sticky parts
  let flag := SquareRootMidpointSpec.isExact used r b sticky
  have positive : 0 < d.val := Nat.zero_lt_of_lt parts.remainder
  have scaled : Scaled a den n fine :=
    ⟨Nat.mul_pos positive (by positivity), Nat.mul_pos positive (by positivity), relation⟩
  obtain ⟨inc, trace, nearest⟩ := rounding n fine out.1 out.2.1 flag d r b sticky direct
  obtain ⟨bracket, _, _, roundAtTarget⟩ := geometry a den n fine _ flag scaled ready
  obtain ⟨roundedNear, unchanged⟩ := roundAtTarget _ nearest
  have room : input.val.length + 2 ≤ 2 * out.1.val.length := by
    rw [correct.rootLength]
    exact spare
  have fits := space input out.1 room correct.floor.1
  exact ⟨out, used, inc, run, correct, count, ready, trace, bracket, roundedNear, unchanged,
    storage contracts.2 out.1 inc e fits domain⟩

end Feelite.SquareRootStorageDecision
