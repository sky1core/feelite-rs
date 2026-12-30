import BoundaryFinalStatementTypes
import BoundaryCommon
import CoreWorld.IntegerProjectionBoundedIntegerEndpoint

namespace Feelite.BoundaryEndpointProof

open Aeneas Aeneas.Std
open BoundarySpec BoundaryCallerSpec BoundaryCommon
open feelite.Feelite

private noncomputable abbrev closure :=
  feelite.eval.iteration_endpoint.closure.Insts.CoreOpsFunctionFnOnceTupleIntegerEndpointErrorEvaluationFailure

private theorem kept (n : I64) (span : Span) (operation : Str) :
    core.result.Result.map_err closure (.Ok n) (span, operation) =
      .ok (.Ok n : Outcome I64) := rfl

private theorem mapped_fractional (span : Span) (operation : Str) :
    core.result.Result.map_err closure (.Err .Fractional : core.result.Result I64 _)
        (span, operation) =
      failed (feelite.eval.failure.subset_stop span operation
        (toStr "an iteration endpoint needs an exact integer")) := rfl

private theorem mapped_magnitude (span : Span) (operation : Str) :
    core.result.Result.map_err closure (.Err .Magnitude : core.result.Result I64 _)
        (span, operation) =
      failed (feelite.eval.failure.subset_stop span operation
        (toStr "iteration endpoints must satisfy absolute value < 10^18")) := rfl

theorem holds : BoundaryFinalStatementTypes.endpoint := by
  intro integers span operation num reads
  let decimal := (RestatementView.stored num).1
  have operand := BoundaryFinalStatementTypes.operand_of_search
    integers.rPositionHolds num (fun notNarrow => reads.resolve_left notNarrow)
  obtain ⟨required, run, allowed⟩ := IntegerProjectionMapOrDischarged.iterationEndpoint
    (IntegerProjectionMapOrDischarged.remaining_iff_contracts.mpr integers) decimal
  dsimp only
  obtain ⟨ref, refRun⟩ := BoundaryFinalStatementTypes.operand_returns integers.rPositionHolds decimal
  have kernel : feelite.feelite_decnum.fixed_index.bounded_integer_endpoint ref = .ok (required) := by
    have refRun' : IntegerProjectionSpec.operand decimal = .ok ref := refRun
    simpa only [refRun', Std.bind_ok] using run
  have read : feelite.number.Number.exact_operand_ref num = .ok ref :=
    operand.trans refRun
  simp only [feelite.eval.iteration_endpoint, read, kernel, Std.bind_ok]
  rw [show value (RestatementView.stored num) = IntegerProjectionSpec.exactValue decimal from rfl]
  cases required with
  | Ok n =>
    obtain ⟨integer, lo, hi⟩ := allowed
    have within : |(n.val : ℚ)| < (10 : ℚ) ^ 18 :=
      abs_lt.mpr ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩
    rw [kept, ← integer]
    refine ⟨fun k same _ => ⟨n, rfl, ?_⟩, fun other => other.elim
      (fun none => (none n.val rfl).elim) (fun large => absurd within (not_lt.mpr large))⟩
    exact Int.cast_injective (α := ℚ) same
  | Err error =>
    cases error with
    | Fractional =>
      rw [mapped_fractional]
      have fractional : (IntegerProjectionSpec.exactValue decimal).den ≠ 1 := allowed
      exact ⟨fun _ same _ => absurd (by rw [same]; simp) fractional, fun _ => ⟨_, rfl⟩⟩
    | Magnitude =>
      obtain ⟨_, outside⟩ := allowed
      rw [mapped_magnitude]
      refine ⟨fun k same within => ?_, fun _ => ⟨_, rfl⟩⟩
      rw [same] at outside within
      simp only [Rat.num_intCast] at outside
      have lower : -(10 ^ 18 : Int) < k := by exact_mod_cast (abs_lt.mp within).1
      have upper : k < (10 ^ 18 : Int) := by exact_mod_cast (abs_lt.mp within).2
      omega

end Feelite.BoundaryEndpointProof
