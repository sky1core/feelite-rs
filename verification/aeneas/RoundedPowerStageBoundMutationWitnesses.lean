import RoundedPowerStageBoundProof

namespace Feelite.RoundedPowerStageBoundMutationWitnesses

open Aeneas Aeneas.Std
open BoundaryPowerSpec (PowerOperands PowerPrecision)
open RoundedPowerDriver (StageBound width)
open PublicClassificationSpec (coefficientValue)

private def operands (coefficient : U64) (power : U32) : PowerOperands :=
  ⟨⟨Array.make 4#usize [coefficient, 0#u64, 0#u64, 0#u64], 0#i64, false⟩,
    power, 0#u8, false, false⟩

private def precision : PowerPrecision := 308#usize

private noncomputable abbrev call := feelite.eval.numeric.PowerOperands.stage_bound

private theorem separate_width {x : PowerOperands} {p : PowerPrecision}
    {operations : Usize} {wide : U128} (run : call x p = .ok (operations, wide)) (n : Nat)
    (different : wide.val ≠ n) :
    ¬ ∃ otherOperations otherWide, call x p = .ok (otherOperations, otherWide) ∧
      otherWide.val = n := by
  rintro ⟨otherOperations, otherWide, otherRun, otherWidth⟩
  have eq := Result.ok_injective (run.symm.trans otherRun)
  exact different ((congrArg (fun pair : Usize × U128 => pair.2.val) eq).trans otherWidth)

theorem reject_precision_without_min (bound : StageBound) :
    ¬ ∃ operations wide, call (operands 73#u64 3#u32) precision = .ok (operations, wide) ∧
      wide.val = precision.val := by
  obtain ⟨operations, wide, run, widthEq, _⟩ :=
    bound (operands 73#u64 3#u32) precision 73 0 rfl (by decide) (by decide) (by decide)
  exact separate_width run precision.val (by rw [widthEq]; decide +kernel)

theorem reject_digits_including_trailing_zeros (bound : StageBound) :
    ¬ ∃ operations wide, call (operands 1200#u64 3#u32) precision = .ok (operations, wide) ∧
      wide.val = min precision.val (width (12 * 10 ^ 2) * (operands 1200#u64 3#u32).power.val) := by
  obtain ⟨operations, wide, run, widthEq, _⟩ :=
    bound (operands 1200#u64 3#u32) precision 12 2 rfl (by decide) (by decide) (by decide)
  apply separate_width run
  rw [widthEq]
  decide +kernel

theorem reject_zero_progress (bound : StageBound) :
    ¬ ∃ operations wide, call (operands 3#u64 2#u32) precision = .ok (operations, wide) ∧
      operations.val = 0 := by
  obtain ⟨operations, wide, run, _, positive⟩ :=
    bound (operands 3#u64 2#u32) precision 3 0 rfl (by decide) (by decide) (by decide)
  rintro ⟨other, digits, run', zero⟩
  have eq := Result.ok_injective (run.symm.trans run')
  have lower := positive (by decide)
  have same := congrArg (fun pair : Usize × U128 => pair.1.val) eq
  change operations.val = other.val at same
  omega

open RoundedPowerStageBoundProof (CoreContracts stage_bound_holds)
open RoundedPowerStageBoundDigits (RPositionFor extractedRightmost)
open RoundedPowerStageBoundDigitWriter (WriterResult)

theorem actual_counterexamples (core : CoreContracts) (rpos : RPositionFor extractedRightmost)
    (writer : WriterResult feelite.feelite_decnum.fixed_decimal_coefficient.coefficient_into_decimal) :
    (∃ operations wide, call (operands 73#u64 3#u32) precision = .ok (operations, wide) ∧
      wide.val ≠ precision.val ∧ wide.val ≠ min precision.val (width 73)) ∧
    (∃ operations wide, call (operands 73#u64 200#u32) precision = .ok (operations, wide) ∧
      wide.val ≠ width 73 * (operands 73#u64 200#u32).power.val) ∧
    (∃ operations wide, call (operands 1200#u64 3#u32) precision = .ok (operations, wide) ∧
      wide.val ≠ min precision.val
        (width (12 * 10 ^ 2) * (operands 1200#u64 3#u32).power.val)) ∧
    (∃ operations wide, call (operands 3#u64 2#u32) precision = .ok (operations, wide) ∧
      operations.val ≠ 0) := by
  obtain ⟨a, aw, ar, av, _⟩ := stage_bound_holds core rpos writer
    (operands 73#u64 3#u32) precision 73 0 rfl (by decide) (by decide) (by decide)
  obtain ⟨d, dw, dr, dv, _⟩ := stage_bound_holds core rpos writer
    (operands 73#u64 200#u32) precision 73 0 rfl (by decide) (by decide) (by decide)
  obtain ⟨b, bw, br, bv, _⟩ := stage_bound_holds core rpos writer
    (operands 1200#u64 3#u32) precision 12 2 rfl (by decide) (by decide) (by decide)
  obtain ⟨c, cw, cr, _, cv⟩ := stage_bound_holds core rpos writer
    (operands 3#u64 2#u32) precision 3 0 rfl (by decide) (by decide) (by decide)
  exact ⟨⟨a, aw, ar, by rw [av]; decide +kernel⟩,
    ⟨d, dw, dr, by rw [dv]; decide +kernel⟩,
    ⟨b, bw, br, by rw [bv]; decide +kernel⟩,
    ⟨c, cw, cr, by have := cv (by decide); omega⟩⟩

#print axioms reject_precision_without_min
#print axioms reject_digits_including_trailing_zeros
#print axioms reject_zero_progress
#print axioms actual_counterexamples

end Feelite.RoundedPowerStageBoundMutationWitnesses
