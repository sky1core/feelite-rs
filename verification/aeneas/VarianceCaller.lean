import VarianceCalculate
import DecimalRootCaller

namespace Feelite.VarianceCaller

open Aeneas Aeneas.Std Result
open DivisionSpec (FixedExactDecimal exactValue decimalValue)
open DivisionCorePremises (wordsValue)
open MeanQuotientRunSpec (word)
open SampleVarianceMomentSpec (Basis Profile nonzero samples folded slot difference outputExp variance)
open DecimalStorage (Fits)
open VarianceWords (Combine)
open VarianceCalculate (Iteration each)
open RootCall.eval.builtin_aggregate.variance (Plan VarianceNumerator)
open RootCall.eval.builtin_aggregate (stddev)
open RootCall.feelite_decnum.wide.mean.limb_workspace (combine_ordered)
open RootCall.diagnostic (Span)
open feelite_decnum
open private logical measured alignment from DecimalVariance

structure Prepared (xs : List FixedExactDecimal) (p : Plan) (d : U64) : Prop where
  inputs : ∃ ys, SumGroupsSpec.Converted xs ys ∧ p.values.val = nonzero ys ∧
    Basis ys p.base ∧ Profile ys p.base p.aligned_words.val
  samples : p.samples.val = xs.length
  positive : 0 < d.val
  count : d.val = xs.length * (xs.length - 1)
  wrap : core.num.nonzero.NonZero.new word d = .ok (some p.denominator)
  get : core.num.nonzero.NonZero.get word p.denominator = .ok d

theorem possible (a : SampleRatioLeaves.Arithmetic)
    (xs : List FixedExactDecimal) (two : 2 ≤ xs.length) (size : xs.length ≤ 2 ^ 20)
    (valid : ∀ x ∈ xs, Fits 76 (exactValue x)) :
    ∃ p d, Prepared xs p d := by
  have leaves := SampleRatioLeaves.premises a
  obtain ⟨ys, converted⟩ := SumGroups.convert SumGroups.padding (MeanGrouping.padding a.shared) xs
  have len := (logical converted).1
  obtain ⟨b, w, d, basis, profile, hd, den, _⟩ :=
    SampleVarianceMoment.statement ⟨alignment a, leaves.prepare⟩ ys (by omega) (by omega)
  have small := (measured converted valid basis profile).1
  obtain ⟨n, wrap, get⟩ := leaves.mean.nonzero.wrap d hd.ne'
  have count : xs.length < 2 ^ UScalarTy.U64.numBits := size.trans_lt (by decide)
  have width : w < 2 ^ UScalarTy.U128.numBits := small.trans_lt (by decide)
  have cap : 4294967295 ≤ Usize.max := by
    rcases Usize.bounds_eq with h | h
    · rw [h, U32.max_eq]
    · rw [h, U64.max_eq]; decide
  have short : (nonzero ys).length ≤ ys.length := List.length_filter_le ..
  let values := alloc.vec.Vec.from (nonzero ys) (by omega)
  let p : Plan := ⟨values, U128.ofNatCore w width, b, U64.ofNatCore xs.length count, n⟩
  refine ⟨p, d, ⟨ys, converted, ?_, basis, ?_⟩, U64.ofNatCore_val_eq _, hd, ?_, wrap, get⟩
  · simp [p, values]
  · simpa only [p, U128.ofNatCore_val_eq] using profile
  · rw [den, len]

theorem encoded (a : SampleRatioLeaves.Arithmetic) (mac : MulCarryContract)
    (combine : Combine combine_ordered) (iter : Iteration each)
    {xs : List FixedExactDecimal} (size : xs.length ≤ 2 ^ 20)
    (valid : ∀ x ∈ xs, Fits 76 (exactValue x)) {p : Plan} {d : U64} (prepared : Prepared xs p d) :
    ∃ v, p.calculate = .ok (v, p.denominator) ∧
      DecimalVariance.Encoded xs v.words.slice p.denominator d v.exponent := by
  obtain ⟨ys, converted, vals, basis, profile⟩ := prepared.inputs
  obtain ⟨len, same⟩ := logical converted
  obtain ⟨small, high⟩ := measured converted valid basis profile
  obtain ⟨v, call, value, exp, short⟩ := VarianceCalculate.calculate a mac combine iter
    (xs := ys) (by omega) p vals (prepared.samples.trans len.symm)
    profile small
  have cap : 4294967295 ≤ Usize.max := by
    rcases Usize.bounds_eq with h | h
    · rw [h, U32.max_eq]
    · rw [h, U64.max_eq]; decide
  refine ⟨v, call, prepared.positive, prepared.count, prepared.wrap, prepared.get, ?_, fun _ => ?_,
    by unfold slot at short; omega, ?_⟩
  · rw [exp]; unfold outputExp; split <;> scalar_tac
  · rw [exp]; unfold outputExp; split <;> omega
  · rw [value, exp]
    have moments := VarianceCalculate.moments profile
    rw [moments.numerator, ← same]
    have nz : (d.val : ℚ) ≠ 0 := by exact_mod_cast prepared.positive.ne'
    rw [variance, len, ← prepared.count, div_mul_cancel₀ _ nz, ← len, moments.pairwise]

open SampleRatioScalingSpec (numerator denominator shift)
open DecimalRootCaller (Mapped)
open feelite.number (WideSlots)
open RestatementView (ValidSlots)

theorem sample (a : SampleRatioLeaves.Arithmetic)
    (domain : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True) (mac : MulCarryContract)
    (combine : Combine combine_ordered) (iter : Iteration each) (span : Span)
    (scale : DecimalScale) (hs : scale.val ≤ 38)
    (xs : List FixedExactDecimal) (two : 2 ≤ xs.length) (size : xs.length ≤ 2 ^ 20)
    (valid : ∀ x ∈ xs, Fits 76 (exactValue x)) (slots : WideSlots) (slotsValid : ValidSlots slots) :
    (∃ p d, Prepared xs p d) ∧
    ∀ p d, Prepared xs p d →
      ∃ v : VarianceNumerator, p.calculate = .ok (v, p.denominator) ∧
        let x := numerator (wordsValue v.words.slice.val) (shift v.exponent scale)
        let y := denominator d.val (shift v.exponent scale)
        0 < y ∧ (x : ℚ) / y * ((10 : ℚ) ^ (-(scale.val : ℤ))) ^ 2 = variance xs ∧
          ∃ out, Mapped span (toStr "stddev") slots (stddev slots v p.denominator scale (toStr "stddev") span) out ∧
            SampleRatioCompose.rangeCorrect x y (-(scale.val : ℤ)) out := by
  refine ⟨possible a xs two size valid, ?_⟩
  intro p d ready
  obtain ⟨v, run, input⟩ := encoded a mac combine iter size valid ready
  obtain ⟨pos, ratio, out, _, correct, mapped⟩ :=
    DecimalRootCaller.stddev_of_contracts a domain slots span (toStr "stddev") scale slotsValid hs v input
  exact ⟨v, run, pos, ratio, out, mapped, correct⟩

def OverflowTarget : Prop :=
  ∀ (a : SampleRatioLeaves.Arithmetic) (mac : MulCarryContract)
    (combine : Combine combine_ordered) (iter : Iteration each) (span : Span)
    (slots : WideSlots) (slotsValid : ValidSlots slots),
    ∃ x y : FixedExactDecimal,
      exactValue x = 9 * 10 ^ 75 ∧ exactValue y = -(9 * 10 ^ 75) ∧
      (∀ z ∈ [x, y], Fits 76 (exactValue z)) ∧
      (∃ p d, Prepared [x, y] p d) ∧
      ∀ p d, Prepared [x, y] p d →
        ∃ v : VarianceNumerator, p.calculate = .ok (v, p.denominator) ∧
          stddev slots v p.denominator 0#u8 (toStr "stddev") span = DecimalRootCaller.overflow slots span (toStr "stddev")

theorem overflow : OverflowTarget := by
  intro a mac combine iter span slots slotsValid
  obtain ⟨x, y, hx, hy, valid, _, counter⟩ := DecimalRootCaller.stddev_overflow a span
  refine ⟨x, y, hx, hy, valid, possible a _ (by norm_num) (by norm_num) valid, ?_⟩
  intro p d prepared
  obtain ⟨v, run, input⟩ := encoded a mac combine iter (by norm_num) valid prepared
  exact ⟨v, run, (counter v p.denominator d input slots slotsValid).1⟩

end Feelite.VarianceCaller
