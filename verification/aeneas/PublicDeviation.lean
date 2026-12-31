import DeviationPrecision

namespace Feelite.PublicDeviation

open Aeneas Aeneas.Std Result
open DivisionSpec (FixedExactDecimal exactValue decimalValue)
open DivisionCorePremises (wordsValue)
open SampleVarianceMomentSpec (variance)
open DecimalStorage (Fits)
open SquareRootScaleGridSpec (Within)
open VarianceWords (Combine)
open VarianceCalculate (Iteration each)
open VarianceCaller (Prepared)
open RootCall.eval.builtin_aggregate.variance (VarianceNumerator)
open RootCall.eval.builtin_aggregate (stddev)
open RootCall.feelite_decnum.wide.mean.limb_workspace (combine_ordered)
open RootCall.diagnostic (Span)
open SampleRatioScalingSpec (numerator denominator shift)
open feelite_decnum
open feelite.number (WideSlots)
open RestatementView (ValidSlots)

theorem bounded {xs : List FixedExactDecimal} (two : 2 ≤ xs.length)
    (valid : ∀ x ∈ xs, Fits 38 (exactValue x)) :
    variance xs ≤ 2 * (10 ^ 38) ^ 2 :=
  DeviationPrecision.bounded two valid

theorem criterion {s k : ℕ} (hs : s ≤ 38) (bound : k ≤ 2 * 10 ^ (38 + s) + 1) :
    Fits 76 (decimalValue k (-(s : ℤ))) ↔ k < 10 ^ 76 ∨ 10 ∣ k := by
  have cap := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 38 + s ≤ 76)
  rw [DeviationPrecision.criterion hs (by omega)]
  by_cases zero : s = 0
  · subst s; norm_num at bound; omega
  · omega

theorem candidates {a b s : ℕ} {out : RootOutcome.Outcome} (hs : s ≤ 38)
    (limit : a < b * (2 * 10 ^ (38 + s)) ^ 2)
    (correct : SampleRatioSpec.Correct a b (-(s : ℤ)) out) :
    ∃ y k, out = .Ok y ∧ Within a b k ∧ exactValue y = decimalValue k (-(s : ℤ)) ∧
      (Fits 76 (exactValue y) ↔ k < 10 ^ 76 ∨ 10 ∣ k) ∧ (s ≤ 37 → Fits 76 (exactValue y)) := by
  obtain ⟨y, k, run, close, eq, bound⟩ :=
    DeviationPrecision.candidates hs (by omega : 38 + s ≤ 76) limit correct
  refine ⟨y, k, run, close, eq, ?_, ?_⟩
  · rw [eq]; exact criterion hs bound
  · intro le
    rw [eq]
    exact DeviationPrecision.safe hs (by omega : 38 + s ≤ 75) bound

theorem sample (a : SampleRatioLeaves.Arithmetic)
    (domain : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True) (mac : MulCarryContract)
    (combine : Combine combine_ordered) (iter : Iteration each) (span : Span)
    (scale : DecimalScale) (hs : scale.val ≤ 38)
    (xs : List FixedExactDecimal) (two : 2 ≤ xs.length) (size : xs.length ≤ Usize.max)
    (valid : ∀ x ∈ xs, Fits 38 (exactValue x)) (slots : WideSlots) (slotsValid : ValidSlots slots) :
    (∃ p d, Prepared xs p d) ∧
    ∀ p d, Prepared xs p d →
      ∃ v : VarianceNumerator, p.calculate = .ok (v, p.denominator) ∧
        let x := numerator (wordsValue v.words.slice.val) (shift v.exponent scale)
        let y := denominator d.val (shift v.exponent scale)
        0 < y ∧ (x : ℚ) / y * ((10 : ℚ) ^ (-(scale.val : ℤ))) ^ 2 = variance xs ∧
        (scale.val ≤ 37 → ¬ SampleRatioCompose.outsideRange x y) ∧
        (SampleRatioCompose.outsideRange x y →
          stddev slots v p.denominator scale (toStr "stddev") span =
            DecimalRootCaller.overflow slots span (toStr "stddev")) ∧
        (¬ SampleRatioCompose.outsideRange x y →
          ∃ (result : FixedExactDecimal) (k : ℕ),
            DecimalRootCaller.Checked result span (toStr "stddev") slots
              (stddev slots v p.denominator scale (toStr "stddev") span) ∧
            exactValue result = decimalValue k (-(scale.val : ℤ)) ∧
            (Fits 76 (exactValue result) ↔ k < 10 ^ 76 ∨ 10 ∣ k) ∧
            (scale.val ≤ 37 → Fits 76 (exactValue result)) ∧
            Within x y k) := by
  obtain ⟨possible, all⟩ := DeviationPrecision.sample a domain mac combine iter span scale hs
    (by omega : 38 + scale.val ≤ 76) xs two size valid slots slotsValid
  refine ⟨possible, ?_⟩
  intro p d ready
  obtain ⟨v, run, pos, eq, small, fail, accepted⟩ := all p d ready
  refine ⟨v, run, pos, eq, fun h => small (by omega), fail, ?_⟩
  intro allowed
  obtain ⟨result, k, call, value, bound, _, rest⟩ := accepted allowed
  refine ⟨result, k, call, value, ?_, ?_, rest⟩
  · rw [value]; exact criterion hs bound
  · intro le
    rw [value]
    exact DeviationPrecision.safe hs (by omega : 38 + scale.val ≤ 75) bound

theorem forced {a b k : ℕ} (pos : 0 < b) (eq : a = b * (2 * (8 * 10 ^ 75) ^ 2))
    (close : Within a b k) : ¬ Fits 76 (decimalValue k (-38)) :=
  DeviationPrecision.forced (s := 38) (by decide) pos eq close

theorem overflow (a : SampleRatioLeaves.Arithmetic)
    (mac : MulCarryContract)
    (combine : Combine combine_ordered) (iter : Iteration each) (span : Span)
    (slots : WideSlots) (slotsValid : ValidSlots slots) :
    ∃ x y : FixedExactDecimal,
      exactValue x = 8 * 10 ^ 37 ∧ exactValue y = -(8 * 10 ^ 37) ∧
      (∀ z ∈ [x, y], Fits 38 (exactValue z)) ∧
      (∃ p d, Prepared [x, y] p d) ∧
      ∀ p d, Prepared [x, y] p d →
        ∃ v : VarianceNumerator, p.calculate = .ok (v, p.denominator) ∧
          stddev slots v p.denominator 38#u8 (toStr "stddev") span = DecimalRootCaller.overflow slots span (toStr "stddev") := by
  obtain ⟨x, y, hx, hy, pair, _⟩ := DeviationPrecision.inputs (s := 38) (by decide)
  exact ⟨x, y, hx, hy, DeviationPrecision.fits_pair (by decide) pair,
    DeviationPrecision.overflow a mac combine iter span 38#u8 (by decide) pair slots slotsValid⟩

end Feelite.PublicDeviation

#print axioms Feelite.PublicDeviation.bounded
#print axioms Feelite.PublicDeviation.criterion
#print axioms Feelite.PublicDeviation.candidates
#print axioms Feelite.PublicDeviation.sample
#print axioms Feelite.PublicDeviation.forced
#print axioms Feelite.PublicDeviation.overflow
