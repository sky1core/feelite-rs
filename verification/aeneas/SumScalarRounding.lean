import SumScalarFinish
import DecimalMean

namespace Feelite.SumScalarRounding

open Aeneas Aeneas.Std
open feelite.feelite_decnum (DecimalScale)
open StackExtract.feelite_decnum.fixed_exact.sum (NarrowSum)
open SumScalarFinish (Divisor RoundedResult canonical_view)
open feelite.Feelite.DivisionSpec (roundHalfEven)

private theorem distance (x : ℚ) :
    let k := roundHalfEven x
    |x - (k : ℚ)| ≤ 1 / 2 ∧ (|x - (k : ℚ)| = 1 / 2 → k % 2 = 0) := by
  let p := x.floor
  let f := x - (p : ℚ)
  have floor : (p : ℚ) ≤ x ∧ x < (p : ℚ) + 1 :=
    Int.floor_eq_iff.mp (DivisionProof.rat_floor_as_int x).symm
  have nonneg : 0 ≤ f := sub_nonneg.mpr floor.1
  have small : f < 1 := by dsimp only [f]; linarith [floor.2]
  change |x - ((if f < 1 / 2 ∨ (f = 1 / 2 ∧ p % 2 = 0) then p else p + 1 : Int) : ℚ)| ≤ 1 / 2 ∧
    (|x - ((if f < 1 / 2 ∨ (f = 1 / 2 ∧ p % 2 = 0) then p else p + 1 : Int) : ℚ)| = 1 / 2 →
      (if f < 1 / 2 ∨ (f = 1 / 2 ∧ p % 2 = 0) then p else p + 1) % 2 = 0)
  by_cases low : f < 1 / 2 ∨ (f = 1 / 2 ∧ p % 2 = 0)
  · simp only [ite_eq_left low]
    change |f| ≤ 1 / 2 ∧ (|f| = 1 / 2 → p % 2 = 0)
    rw [abs_of_nonneg nonneg]
    constructor
    · exact low.elim le_of_lt fun h => h.1.le
    · intro equal
      exact low.elim (fun lt => (ne_of_lt lt equal).elim) And.right
  · simp only [ite_eq_right low, Int.cast_add, Int.cast_one, ← sub_sub]
    change |f - 1| ≤ 1 / 2 ∧ (|f - 1| = 1 / 2 → (p + 1) % 2 = 0)
    rw [abs_of_neg (sub_neg.mpr small)]
    have high : 1 / 2 ≤ f := le_of_not_gt (fun lt => low (Or.inl lt))
    constructor
    · linarith
    · intro equal
      have tie : f = 1 / 2 := by linarith
      have odd : p % 2 ≠ 0 := fun even => low (Or.inr ⟨tie, even⟩)
      omega

private theorem nearest (x : ℚ) (z : Int) :
    let k := roundHalfEven x
    |x - (k : ℚ)| ≤ |x - (z : ℚ)| ∧
      (z ≠ k → |x - (k : ℚ)| = |x - (z : ℚ)| → k % 2 = 0) := by
  let k := roundHalfEven x
  change |x - (k : ℚ)| ≤ |x - (z : ℚ)| ∧
    (z ≠ k → |x - (k : ℚ)| = |x - (z : ℚ)| → k % 2 = 0)
  by_cases same : z = k
  · simp [same]
  · have spacingI : (1 : Int) ≤ |z - k| := by
      have nonzero : z - k ≠ 0 := sub_ne_zero.mpr same
      rcases le_total z k with low | high
      · rw [abs_of_nonpos (sub_nonpos.mpr low)]
        omega
      · rw [abs_of_nonneg (sub_nonneg.mpr high)]
        omega
    have spacing : (1 : ℚ) ≤ |(z : ℚ) - (k : ℚ)| := by exact_mod_cast spacingI
    have triangle := abs_sub_le (z : ℚ) x (k : ℚ)
    rw [abs_sub_comm (z : ℚ) x] at triangle
    obtain ⟨bound, even⟩ := distance x
    change |x - (k : ℚ)| ≤ 1 / 2 at bound
    refine ⟨by linarith, fun _ tie => even (by linarith)⟩

def tick (q : ℚ) (count scale : Nat) : Int :=
  roundHalfEven ((q / count) * 10 ^ scale)

theorem rounded (q : ℚ) (count scale : Nat) (positive : 0 < count) :
    DecimalMean.Rounded q count scale (tick q count scale) := by
  let x := (q / count) * 10 ^ scale
  have npos : (0 : ℚ) < count := by exact_mod_cast positive
  have scaled : q * 10 ^ scale = x * count := by
    dsimp only [x]
    field_simp
  intro z
  unfold tick
  rw [scaled, ← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_of_pos npos]
  obtain ⟨near, even⟩ := nearest x z
  exact ⟨mul_le_mul_of_nonneg_right near npos.le,
    fun diff tie => even diff (mul_right_cancel₀ npos.ne' tie)⟩

theorem required_value (q : ℚ) (n : Nat) (scale : feelite.feelite_decnum.DecimalScale) :
    feelite.Feelite.DivisionSpec.requiredValue (.HalfEven scale) (q / n) =
      DivisionSpec.decimalValue (tick q n scale.val) (-(scale.val : Int)) := by
  have reciprocal : (q / n) / (10 : ℚ) ^ (-(scale.val : Int)) = (q / n) * 10 ^ scale.val := by
    rw [zpow_neg, div_inv_eq_mul, zpow_natCast]
  rw [feelite.Feelite.DivisionSpec.requiredValue, reciprocal, DivisionProof.decimalValue_eq]
  rfl

theorem outside_iff (q : ℚ) (n : Nat) (scale : feelite.feelite_decnum.DecimalScale) (positive : 0 < n) :
    feelite.Feelite.DivisionProof.outsideRoundingRange (.HalfEven scale) (q / n) ↔
      ¬ DecimalMean.withinRange q n scale.val (tick q n scale.val) := by
  let s := scale.val
  let k := tick q n s
  have grid : (10 : ℚ) ^ (-(s : Int)) = ((10 : ℚ) ^ s)⁻¹ := by rw [zpow_neg, zpow_natCast]
  have powPos : 0 < (10 : ℚ) ^ s := by positivity
  have nPos : (0 : ℚ) < n := by exact_mod_cast positive
  have exact_iff : q / n = (k : ℚ) * (10 : ℚ) ^ (-(s : Int)) ↔ q * 10 ^ s = k * n := by
    rw [grid, ← div_eq_mul_inv, div_eq_div_iff nPos.ne' powPos.ne']
  have mag_iff : (10 ^ 76 : ℚ) * (10 : ℚ) ^ (-(s : Int)) ≤
      |(k : ℚ) * (10 : ℚ) ^ (-(s : Int))| ↔ 10 ^ 76 ≤ k.natAbs := by
    have stepPos : 0 < (10 : ℚ) ^ (-(s : Int)) := zpow_pos (by norm_num) _
    rw [abs_mul, abs_of_pos stepPos, mul_le_mul_iff_of_pos_right stepPos]
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast (Iff.rfl : 10 ^ 76 ≤ k.natAbs ↔ 10 ^ 76 ≤ k.natAbs)
  unfold feelite.Feelite.DivisionProof.outsideRoundingRange feelite.Feelite.DivisionProof.exceedsTicks
  rw [required_value, DivisionProof.decimalValue_eq, Nat.cast_pow, Nat.cast_ofNat]
  change (q / n ≠ (k : ℚ) * 10 ^ (-(s : Int)) ∧
    (10 ^ 76 : ℚ) * 10 ^ (-(s : Int)) ≤ |(k : ℚ) * 10 ^ (-(s : Int))|) ↔
      ¬ (q * 10 ^ s = k * n ∨ k.natAbs < 10 ^ 76)
  exact (and_congr exact_iff.not mag_iff).trans (by rw [not_or, not_lt])

theorem rounded_publication
    (q : ℚ) (n : Nat) (scale : DecimalScale) (positive : 0 < n)
    (r : core.result.Result feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal
      feelite.feelite_decnum.fixed_exact.normalized.FixedExactError)
    (rounded : RoundedResult (q / n) scale r)
    (normal : ∀ d, r = .Ok d → feelite.Feelite.DivisionCorePremises.Canonical (RestatementView.toFixed d)) :
    let k := SumScalarRounding.tick q n scale.val
    DecimalMean.Rounded q n scale.val k ∧
      (DecimalMean.withinRange q n scale.val k →
        SumBoundary.StoredView (DivisionSpec.decimalValue k (-(scale.val : Int))) r) ∧
      (¬ DecimalMean.withinRange q n scale.val k → r = .Err .Unrepresentable) := by
  dsimp only
  have outside := SumScalarRounding.outside_iff q n scale positive
  refine ⟨SumScalarRounding.rounded q n scale.val positive, ?_, fun large => rounded.1 (outside.mpr large)⟩
  intro within
  have allowed := rounded.2 (fun large => outside.mp large within)
  rw [SumScalarRounding.required_value] at allowed
  cases r with
  | Err error =>
    cases error
    intro ⟨m, e, magnitude, bounds, value⟩
    exact allowed ⟨m, e, magnitude, bounds, value⟩
  | Ok d =>
    let x := RestatementView.toFixed d
    change DivisionSpec.exactValue (SumLink.decimal x) = _ ∧ DivisionNormalizeCanonical.Canonical (SumLink.decimal x)
    have value : DivisionSpec.exactValue (SumLink.decimal x) = feelite.Feelite.DivisionSpec.exactValue x := by
      unfold DivisionSpec.exactValue feelite.Feelite.DivisionSpec.exactValue
      rfl
    have normalized := normal d rfl
    exact ⟨value.trans allowed, canonical_view x normalized.zero normalized.reduced⟩

theorem rounded_stored_of
    (search : ExactComparisonPremiseModels.RPositionPremise NumberMagnitude.extractedRPosition)
    (total : NarrowSum) (divisor : Divisor) (scale : DecimalScale) (word : U64)
    (get : feelite_decnum.core.num.nonzero.NonZero.get
      feelite_decnum.U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner divisor = .ok word)
    (positive : 0 < word.val) (division : SumScalarFinish.CheckedHalfEven scale) :
    ∃ k r, NarrowSum.rounded total divisor scale = .ok r ∧
      DecimalMean.Rounded (SumByWidth.value total) word.val scale.val k ∧
      (DecimalMean.withinRange (SumByWidth.value total) word.val scale.val k →
        SumBoundary.StoredView (DivisionSpec.decimalValue k (-(scale.val : Int))) r) ∧
      (¬ DecimalMean.withinRange (SumByWidth.value total) word.val scale.val k →
        r = .Err .Unrepresentable) := by
  obtain ⟨r, run, correct, normal⟩ :=
    SumScalarFinish.rounded_canonical_of search total divisor scale word get positive division
  exact ⟨SumScalarRounding.tick (SumByWidth.value total) word.val scale.val, r, run,
    rounded_publication (SumByWidth.value total) word.val scale positive r correct normal⟩

theorem aggregate_rounded_stored {I : Type}
    {reader : core.iter.traits.iterator.Iterator I feelite.number.Number}
    {copy : core.clone.Clone I} {numbers : I} {total : NarrowSum}
    (selected : SumScalarExecution.Selected reader copy numbers total) (count : Usize)
    (search : ExactComparisonPremiseModels.RPositionPremise NumberMagnitude.extractedRPosition)
    (divisor : Divisor) (scale : DecimalScale) (word : U64)
    (get : feelite_decnum.core.num.nonzero.NonZero.get
      feelite_decnum.U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner divisor = .ok word)
    (positive : 0 < word.val) (division : feelite.Feelite.DivisionCorePremises.Contracts)
    (scaleBound : scale.val ≤ 38) :
    ∃ k r, StackExtract.eval.builtin_aggregate.aggregate_sum reader copy count numbers (.Rounded divisor) scale = .ok r ∧
      DecimalMean.Rounded (SumByWidth.value total) word.val scale.val k ∧
      (DecimalMean.withinRange (SumByWidth.value total) word.val scale.val k →
        SumBoundary.StoredView (DivisionSpec.decimalValue k (-(scale.val : Int))) r) ∧
      (¬ DecimalMean.withinRange (SumByWidth.value total) word.val scale.val k →
        r = .Err .Unrepresentable) := by
  rw [SumScalarExecution.aggregate_selected selected count (.Rounded divisor) scale]
  exact rounded_stored_of search total divisor scale word get positive
    (SumScalarFinish.checked_half_even division scale scaleBound)

end Feelite.SumScalarRounding
