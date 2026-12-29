import SampleVarianceMomentSpec
import SumDecimalAlignmentShift
import AggregateDecimalDownshiftPrefix

namespace Feelite.SampleVarianceMoment

open Aeneas Aeneas.Std
open SampleVarianceMomentSpec
open private gap_returns i64_bounds from SumDecimalAlignmentShift

theorem measure : MeasureStatement := by
  intro contracts b x hBase hNonzero
  obtain ⟨gap, hGap, hGapValue⟩ := gap_returns x.exponent b
  have hExponentBounds := i64_bounds x.exponent
  have hBaseBounds := i64_bounds b
  let d := IScalar.hcast .U64 gap
  have hCast := IScalar.hcast_inBounds_spec .U64 gap (by
    rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq, hGapValue]
    omega)
  have hD : (d.val : Int) = gap.val := by
    simpa only [d, Std.lift, WP.spec_ok] using hCast
  have hShift : d.val = shift b x := by
    unfold shift
    omega
  let p := UScalar.cast .U128 d
  have hP : p.val = d.val := by
    have hBound := U64.lt_succ_max d
    have hWide := UScalar.cast_inBounds_spec .U128 d (by
      rw [UScalar.max_UScalarTy_U128_eq, U128.max_eq]
      omega)
    simpa only [p, Std.lift, WP.spec_ok] using hWide
  obtain ⟨u, hUsed, hTrim⟩ := AggregateDecimalDownshift.used_correct contracts x.coefficient.to_slice
  have hUsedPos : 0 < u.val := by
    apply Nat.pos_of_ne_zero
    intro hu
    apply hNonzero
    have hValue := hTrim.value
    simpa only [hu, List.take_zero, DivisionProof.words_nil, DivisionProof.slice_array_val,
      ← DivisionProof.coefficient_words] using hValue.symm
  obtain ⟨v, hSteps, hStepsValue, _⟩ := SumDecimalAlignment.steps p
  have hPShift := hP.trans hShift
  refine ⟨u.val + v.val, ⟨gap, d, hGap, hGapValue, hD.symm, hShift⟩, ?_⟩
  exact ⟨u, p, v, hUsed, DivisionProof.slice_array_val x.coefficient ▸ hTrim, hUsedPos,
    hPShift, hSteps, hStepsValue.trans (congrArg SumDecimalAlignmentSpec.count hPShift), rfl⟩

end Feelite.SampleVarianceMoment
