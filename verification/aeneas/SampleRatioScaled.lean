import SampleRatioScaling
import SampleRatioScaledTail
import SampleRatioScaledPrepare

namespace Feelite.SampleRatioScaled

open Aeneas Aeneas.Std Result ControlFlow
open DivisionCorePremises (wordsValue radix)
open DivisionProof (checked Trimmed)
open AggregateDecimalExpansionSpec (blocks)
open MeanQuotientRunSpec (Premises)
open SampleRatioScalingSpec (shift gained lost numerator denominator Chosen)
open SampleRatioSpec (Correct Inputs)
open SampleRatioCompose (Divisor divisorWord DivisorPositive ScaledCase)
open SampleRatioScaling (scale_run neg_run)
open SampleRatioScaledPrepare (Direction scaled_run)
open SampleRatioScaledTail (rounded_tail)
open feelite_decnum
open feelite_decnum.fixed_sqrt.sample_ratio

set_option linter.auxLemma false in
private theorem midpoint_match {T : Type} (o : Ordering) (lo eq hi : Unit → T) :
    SampleRatioScaledTail.increment.match_1 (fun _ => T) o lo eq hi =
      sample_ratio.match_1 (fun _ => T) o lo eq hi := by
  cases o <;> rfl

theorem rounded_case (p : Premises) (contracts : ScaledRadicandSpec.Contracts)
    (positive : DivisorPositive) (comparison : SignedSumAccumulatorSpec.Comparison)
    (combine : TranscendentalIntervalKernelSpec.Combine radix_carry.combine_equal_width.byOp) :
  ∀ (words : Slice U64) (n : Divisor) (d : U128) (e : I128) (scale : DecimalScale)
    (grid : ScaleDirection),
    core.num.nonzero.NonZero.get divisorWord n = .ok d → Inputs words e scale →
    wordsValue words.val ≠ 0 →
    ratio_scaling words e scale = .ok (.Scaled grid) →
    Chosen words (shift e scale) (.Scaled grid) →
    ∃ out, sample_ratio words n e scale = .ok out ∧
      SampleRatioCompose.nearestAtScale (numerator (wordsValue words.val) (shift e scale))
        (denominator d.val (shift e scale)) (-(scale.val : Int)) out := by
  intro words n d e scale grid get inputs valueNe scalingRun chosen
  have drop : AggregateDecimalDownshiftSpec.Contracts := contracts.2.1
  obtain ⟨u, used, trimmed⟩ := AggregateDecimalDownshift.used_correct drop words
  have hu : ¬ u = 0#usize := by
    intro h
    apply valueNe
    have value := trimmed.value
    rw [h] at value
    rw [← value]
    rfl
  have usize : 4294967295 ≤ Usize.max := by
    rcases Usize.bounds_eq with eq | eq <;> rw [eq] <;> simp [U32.max_eq, U64.max_eq]
  have usizeLt : Usize.max < 2 ^ 64 := by
    rcases Usize.bounds_eq with eq | eq <;> rw [eq] <;> simp [U32.max_eq, U64.max_eq]
  have lengthBound := inputs.length
  have scaleBound := inputs.scale
  simp only [Chosen] at chosen
  obtain ⟨zlo, direction⟩ := chosen
  have zhi : shift e scale ≤ 228 := by
    have := inputs.upper valueNe
    unfold shift
    omega
  obtain ⟨i, iDef⟩ : ∃ i, gained (shift e scale) = i := ⟨_, rfl⟩
  obtain ⟨j, jDef⟩ : ∃ j, lost (shift e scale) = j := ⟨_, rfl⟩
  have shiftDiff : (i : Int) - j = shift e scale := by
    rw [← iDef, ← jDef]
    exact Int.toNat_sub_toNat_neg _
  have iBound : i ≤ 228 := by
    rw [← iDef, gained, Int.toNat_le]
    exact zhi
  have jBound : j ≤ 20 * words.val.length + 2 := by
    rw [← jDef, lost, Int.toNat_le]
    push_cast
    exact neg_le.mp zlo
  have limit : i + j ≤ 2 ^ 100 := by omega
  have blocksLe : blocks (i - j) ≤ 12 := by
    unfold blocks
    omega
  have way : Direction grid i j := by
    rw [← shiftDiff] at direction
    unfold Direction
    cases grid <;>
      obtain ⟨sign, magnitude⟩ := direction <;> constructor <;> omega
  obtain ⟨c, scaleRun, cVal⟩ := scale_run scale
  obtain ⟨stored, negRun, storedVal⟩ := neg_run (core.convert.num.FromI128I32.from c)
    (by rw [core.convert.num.FromI128I32.from_val_eq, cVal]; omega)
  rw [core.convert.num.FromI128I32.from_val_eq, cVal] at storedVal
  obtain ⟨target, targetScale⟩ : ∃ target : I64, target.val = -(scale.val : Int) :=
    ⟨I64.ofIntCore (-(scale.val : Int)) (by constructor <;> scalar_tac), I64.ofInt_val_eq _⟩
  have same : stored = core.convert.num.FromI128I64.from target := by
    apply IScalar.eq_of_val_eq
    rw [core.convert.num.FromI128I64.from_val_eq, storedVal, targetScale]
  have range : u ≤ words.length := trimmed.1
  obtain ⟨s, indexRun, sVal, _⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨u⟩ words range)
  change s.val = words.val.slice 0 u.val at sVal
  rw [List.slice_zero_j] at sVal
  have indexRun' : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeToUsizeSlice U64) words ⟨u⟩ = ok s := indexRun
  have sValue : wordsValue s.val = wordsValue words.val := by rw [sVal]; exact trimmed.value
  have sLen : s.val.length ≤ words.val.length := by
    rw [sVal, List.length_take]; exact Nat.min_le_right _ _
  have room : (s.val.length + blocks (i - j)) * 32 ≤ Usize.max := by omega
  obtain ⟨val, k, a, prepareRun, _, prepared⟩ := scaled_run p contracts positive comparison combine get s
    grid i j way (by omega) limit
  have slice : alloc.vec.Vec.deref val.input = val.input.slice := by
    apply Slice.ext
    simp [alloc.vec.Vec.deref]
    rfl
  have index : val.input.val.length * 32 ≤ Usize.max :=
    (Nat.mul_le_mul_right 32 prepared.length).trans room
  have scaled := prepared.scale
  rw [← slice] at scaled
  have tmin : -38 ≤ target.val := by rw [targetScale]; omega
  have tmax : target.val ≤ 0 := by rw [targetScale]; exact neg_nonpos.mpr (Int.natCast_nonneg _)
  obtain ⟨out, tailRun, correct⟩ := rounded_tail p contracts get val target s i j k.val
    a tmin tmax prepared.parts scaled index
  refine ⟨out, ?_, ?_⟩
  · unfold sample_ratio
    have wide : lift (core.convert.num.FromI128I32.from c) =
        ok (core.convert.num.FromI128I32.from c) := rfl
    simp only [used, Std.bind_ok, SampleRatioCompose.bounded inputs.upper fun h => (valueNe h).elim]
    simp only [hu, ite_false, scalingRun, scaleRun, wide, negRun, same, indexRun', prepareRun,
      Std.bind_ok]
    simpa only [SampleRatioScaledTail.tail, SampleRatioScaledTail.increment, divisorWord,
      midpoint_match,
      Std.bind_tc_eq, Std.bind_assoc, Std.bind_ok, Std.uncurry_apply_pair, Std.lift] using tailRun
  · unfold numerator denominator
    rw [iDef, jDef, ← sValue, ← targetScale]
    exact correct

theorem scaled_case (p : Premises) (contracts : ScaledRadicandSpec.Contracts)
    (positive : DivisorPositive) (comparison : SignedSumAccumulatorSpec.Comparison)
    (combine : TranscendentalIntervalKernelSpec.Combine radix_carry.combine_equal_width.byOp) : ScaledCase := by
  intro words n d e scale grid get inputs valueNe scalingRun chosen
  obtain ⟨out, run, full⟩ :=
    rounded_case p contracts positive comparison combine words n d e scale grid get inputs valueNe scalingRun chosen
  exact ⟨out, run, full⟩

theorem traced (p : Premises) (contracts : ScaledRadicandSpec.Contracts)
    (positive : DivisorPositive) (comparison : SignedSumAccumulatorSpec.Comparison)
    (combine : TranscendentalIntervalKernelSpec.Combine radix_carry.combine_equal_width.byOp)
    (scaling : SampleRatioScalingSpec.Target ratio_scaling) :
    SampleRatioCompose.tracedAtScale :=
  SampleRatioCompose.composed positive contracts.2.1 scaling (scaled_case p contracts positive comparison combine)

/-- `sample_ratio` meets its statement whenever `ratio_scaling` meets its own. -/
theorem statement (p : Premises) (contracts : ScaledRadicandSpec.Contracts)
    (positive : DivisorPositive) (comparison : SignedSumAccumulatorSpec.Comparison)
    (combine : TranscendentalIntervalKernelSpec.Combine radix_carry.combine_equal_width.byOp)
    (scaling : SampleRatioScalingSpec.Target ratio_scaling) :
    SampleRatioCompose.targetAtScale sample_ratio := by
  intro words n d e scale get inputs
  obtain ⟨out, run, correct⟩ := traced p contracts positive comparison combine scaling words n d e scale get inputs
  exact ⟨out, run, SampleRatioCompose.correctAtScale correct⟩

#print axioms statement

end Feelite.SampleRatioScaled
