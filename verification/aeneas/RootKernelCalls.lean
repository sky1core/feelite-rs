import AggregateArithmetic
import RootCallerDigits
import RootTick
import ScaledRadicandProof
import SampleVarianceMomentReady

namespace Feelite.RootKernelCalls

open Aeneas Aeneas.Std
open DecimalStorage (Fits)
open DivisionSpec (FixedExactDecimal exactValue decimalValue)
open DivisionCorePremises (wordsValue)
open RestoringSquareRootSpec (Words)
open ScaledRadicandSpec (Prepared PreparedSteps)
open SampleVarianceMomentSpec (variance)
open RootCall.diagnostic (Span)
open RootCall.eval.builtin_aggregate (stddev)
open RootCall.eval.builtin_aggregate.variance (VarianceNumerator)
open feelite_decnum
open fixed_sqrt.sample_ratio
open SampleRatioScalingSpec (Chosen numerator denominator shift)

theorem premises (c : AggregateArithmetic.Calls) : SampleRatio.Premises :=
  SampleRatioLeaves.premises
    (AggregateArithmetic.arithmetic c)

theorem padding (c : AggregateArithmetic.Calls) : SumGroupsSpec.Padding :=
  MeanGrouping.padding (AggregateArithmetic.arithmetic c).shared

def PreparationStatement : Prop :=
  AggregateArithmetic.Calls →
    ∀ (s : Words) (d : U64) (i j : Nat) (k : U128) (h : Nat), 0 < d.val →
      k.val = j - i → h = i - j →
      (h ≠ 0 → s.val.length + AggregateDecimalExpansionSpec.blocks h < Usize.max) →
      ∃ input t b a sticky, Prepared s d i j k h input t b a sticky ∧
        PreparedSteps s d k h input t b a sticky

theorem preparation : PreparationStatement :=
  fun c => ScaledRadicand.preparation_with_division (premises c).prepare

def ReadyStatement : Prop :=
  AggregateArithmetic.Calls →
    ∀ (v : ℚ) (a : Nat) (e : Int) (d : U64), 0 < d.val →
      decimalValue (a : Int) e = v * d.val → SampleVarianceMomentSpec.ReadyWithDivision v a e d

theorem ready : ReadyStatement :=
  fun c => SampleVarianceMoment.ready_with_division (premises c).prepare

def BoundaryStatement : Prop :=
  AggregateArithmetic.Calls →
    (∀ (b : Bool) (v : FixedExactDecimal),
      core.bool.Bool.then_some b v = .ok (if b then some v else none)) →
    DecimalSqrt.boundaryAtScale

theorem boundary : BoundaryStatement :=
  fun c thenSome => DecimalSqrt.boundary ⟨premises c, padding c, thenSome⟩

def PathsStatement : Prop :=
  AggregateArithmetic.Calls →
    ∀ (v : FixedExactDecimal) (scale : DecimalScale), Fits 76 (exactValue v) → scale.val ≤ 38 →
      ∃ r, fixed_sqrt.NonnegativeRadicand.without_padding v = .ok r ∧
        exactValue r = exactValue v ∧
        ((∃ z, fixed_sqrt.decimal_sqrt r scale = .ok (.Ok z) ∧
          z.coefficient.val = List.replicate 4 0#u64 ∧ z.exponent = 0#i64 ∧ z.negative = false) ∨
         ∃ (s : Slice U64) (one : SampleRatioCompose.Divisor) (g : ScaleDirection),
           let e := core.convert.num.FromI128I64.from r.exponent
           fixed_sqrt.decimal_sqrt r scale = sample_ratio s one e scale ∧
           core.num.nonzero.NonZero.get SampleRatioCompose.divisorWord one = .ok 1#u128 ∧
           wordsValue s.val = wordsValue r.coefficient.val ∧ wordsValue s.val ≠ 0 ∧
           ratio_scaling s e scale = .ok (.Scaled g) ∧
           Chosen s (shift e scale) (.Scaled g))

theorem paths : PathsStatement :=
  fun c => StoredRoot.paths (premises c) (padding c)

def SqrtTickStatement : Prop :=
  AggregateArithmetic.Calls →
    ∀ (x : FixedExactDecimal) (scale : DecimalScale), scale.val ≤ 38 → Fits 76 (exactValue x) →
      0 ≤ exactValue x → (¬ ∃ k : ℕ, exactValue x = (decimalValue k (-(scale.val : ℤ))) ^ 2) →
      ∃ r y, fixed_sqrt.NonnegativeRadicand.without_padding x = .ok r ∧
        fixed_sqrt.decimal_sqrt r scale = .ok (.Ok y) ∧ Fits 76 (exactValue y) ∧
        |exactValue y| < (10 : ℚ) ^ (76 - (scale.val : ℤ))

theorem sqrtTick : SqrtTickStatement :=
  fun c => RootTick.sqrt (AggregateArithmetic.arithmetic c)

def DeviationStatement : Prop :=
  AggregateArithmetic.Calls →
    ∀ {xs words n d e}, DecimalVariance.Encoded xs words n d e →
      ∀ (scale : DecimalScale), scale.val ≤ 38 →
      (¬ ∃ k : ℕ, variance xs = (decimalValue k (-(scale.val : ℤ))) ^ 2) →
      let a := numerator (wordsValue words.val) (shift e scale)
      let b := denominator d.val (shift e scale)
      if b * (2 * 10 ^ 76 - 1) ^ 2 ≤ 4 * a then
        sample_ratio words n e scale = .ok (.Err .CoefficientOverflow)
      else
        ∃ y, sample_ratio words n e scale = .ok (.Ok y) ∧ Fits 76 (exactValue y) ∧
          |exactValue y| < (10 : ℚ) ^ (76 - (scale.val : ℤ))

theorem deviation : DeviationStatement :=
  fun c => RootTick.deviation (AggregateArithmetic.arithmetic c)

def StddevCallStatement : Prop :=
  AggregateArithmetic.Calls →
    (PublicClassificationPremises.StorageContracts DecimalClassificationProved.Calls True) →
    ∀ (slots : feelite.number.WideSlots) (span : Span) (op : Str) (scale : DecimalScale),
      RestatementView.ValidSlots slots → scale.val ≤ 38 →
    ∀ {xs : List FixedExactDecimal} (v : VarianceNumerator) {n : SampleRatioCompose.Divisor} {d : U128},
      DecimalVariance.Encoded xs v.words.slice n d v.exponent →
      let x := numerator (wordsValue v.words.slice.val) (shift v.exponent scale)
      let y := denominator d.val (shift v.exponent scale)
      0 < y ∧ (x : ℚ) / y * ((10 : ℚ) ^ (-(scale.val : ℤ))) ^ 2 = variance xs ∧
        ∃ out, DecimalRootCaller.Mapped span op slots (stddev slots v n scale op span) out ∧
          SampleRatioCompose.rangeCorrect x y (-(scale.val : ℤ)) out

theorem stddevCall : StddevCallStatement := by
  intro c contracts slots span op scale valid bound xs numerator n d encoded
  obtain ⟨pos, ratio, value, _, correct, mapped⟩ :=
    DecimalRootCaller.stddev_call (AggregateArithmetic.arithmetic c)
      contracts slots span op scale valid bound numerator encoded
  exact ⟨pos, ratio, value, mapped, correct⟩

end Feelite.RootKernelCalls

#print axioms Feelite.RootKernelCalls.preparation
#print axioms Feelite.RootKernelCalls.ready
#print axioms Feelite.RootKernelCalls.boundary
#print axioms Feelite.RootKernelCalls.paths
#print axioms Feelite.RootKernelCalls.sqrtTick
#print axioms Feelite.RootKernelCalls.deviation
#print axioms Feelite.RootKernelCalls.stddevCall
