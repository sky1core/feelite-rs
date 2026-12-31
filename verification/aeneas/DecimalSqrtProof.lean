import DecimalStorage
import SampleRatioProof
import SumGroupsPadding

namespace Feelite.DecimalSqrt

open Aeneas Aeneas.Std Result
open DivisionCorePremises (wordsValue)
open DivisionProof (checked)
open SampleRatioSpec (Inputs)
open DecimalStorage (Fits)
open feelite_decnum
open DivisionSpec (FixedExactDecimal exactValue)
open RootOutcome (Outcome)
open SampleRatioScalingSpec (numerator denominator)

/-- The exponent `z` for which the stored magnitude `c * 10 ^ e` is `c * 10 ^ z`
squared quanta of `10 ^ (-scale)`. -/
def shift (input : FixedExactDecimal) (scale : DecimalScale) : Int :=
  input.exponent.val + 2 * (scale.val : Int)

/-- For a stored magnitude `c * 10 ^ e` that fits 76 digits and a scale of at
most 38 places, the kernel returns a result that is correct for the root of that
magnitude at the scale. The sign field of the input is not read. -/
def targetAtScale (kernel : FixedExactDecimal → DecimalScale → Result Outcome) : Prop :=
  ∀ (input : FixedExactDecimal) (scale : DecimalScale), scale.val ≤ 38 →
    Fits 76 (exactValue input) → ∃ out, kernel input scale = .ok out ∧
      SampleRatioCompose.rangeCorrect (numerator (wordsValue input.coefficient.val) (shift input scale))
        (denominator 1 (shift input scale)) (-(scale.val : Int)) out

/-- The decnum operations of `sqrt` on a stored value that fits 76 digits and a
scale of at most 38 places. `NonnegativeRadicand::new` refuses exactly the
negative values. For an accepted value, `NonnegativeRadicand::without_padding`
followed by the kernel returns a result that is correct for a ratio `a / b` whose
product with the squared quantum is that value. -/
def boundaryAtScale : Prop :=
  ∀ (value : FixedExactDecimal) (scale : DecimalScale), scale.val ≤ 38 →
    Fits 76 (exactValue value) →
    ∃ accepted, fixed_sqrt.NonnegativeRadicand.new value = .ok accepted ∧
      match accepted with
      | none => exactValue value < 0
      | some input => 0 ≤ exactValue value ∧
          ∃ reduced out,
            fixed_sqrt.NonnegativeRadicand.without_padding input = .ok reduced ∧
            fixed_sqrt.decimal_sqrt reduced scale = .ok out ∧
            ∃ a b : Nat, 0 < b ∧
              (a : ℚ) / b * ((10 : ℚ) ^ (-(scale.val : Int))) ^ 2 = exactValue value ∧
              SampleRatioCompose.rangeCorrect a b (-(scale.val : Int)) out

/-- The squared ratio that `Target` passes to `Correct`, times the squared
quantum, is the stored magnitude. -/
theorem radicand (c : Nat) (e : Int) (s : Nat) :
    ((SampleRatioScalingSpec.numerator c (e + 2 * (s : Int)) : ℚ) /
        (SampleRatioScalingSpec.denominator 1 (e + 2 * (s : Int)) : ℚ)) *
      ((10 : ℚ) ^ (-(s : Int))) ^ 2 = (c : ℚ) * (10 : ℚ) ^ e := by
  have ten : (10 : ℚ) ≠ 0 := by norm_num
  have ratio : ∀ z : Int, ((SampleRatioScalingSpec.numerator c z : ℚ) /
      (SampleRatioScalingSpec.denominator 1 z : ℚ)) = (c : ℚ) * (10 : ℚ) ^ z := by
    intro z
    unfold SampleRatioScalingSpec.numerator SampleRatioScalingSpec.denominator
      SampleRatioScalingSpec.gained SampleRatioScalingSpec.lost
    rcases le_or_gt 0 z with h | h
    · have l0 : (-z).toNat = 0 := by omega
      have g : ((z.toNat : Nat) : Int) = z := Int.toNat_of_nonneg h
      rw [l0, pow_zero, Nat.mul_one, Nat.cast_one, div_one, Nat.cast_mul, Nat.cast_pow]
      conv_rhs => rw [← g, zpow_natCast]
      norm_num
    · have g0 : z.toNat = 0 := by omega
      have l : (((-z).toNat : Nat) : Int) = -z := Int.toNat_of_nonneg (by omega)
      have zEq : z = -(((-z).toNat : Nat) : Int) := by omega
      rw [g0, pow_zero, Nat.mul_one, Nat.one_mul, Nat.cast_pow]
      conv_rhs => rw [zEq, zpow_neg, zpow_natCast]
      norm_num
      rfl
  rw [ratio, ← zpow_natCast ((10 : ℚ) ^ (-(s : Int))) 2, ← zpow_mul, mul_assoc, ← zpow_add₀ ten]
  congr 2
  push_cast
  ring

theorem min_run (p : MeanQuotientRunSpec.Premises) : ∃ one : MeanQuotientRunSpec.Divisor,
    core.num.nonzero.NonZeroU64NonZeroU64Inner.MIN = ok one ∧
    core.num.nonzero.NonZero.get MeanQuotientRunSpec.word one = ok 1#u64 := by
  obtain ⟨one, made, value⟩ := p.nonzero.wrap 1#u64 (by decide)
  refine ⟨one, ?_, value⟩
  unfold core.num.nonzero.NonZeroU64NonZeroU64Inner.MIN
  simp only [made, Std.bind_ok, core.option.Option.unwrap]
  rfl

theorem arguments (p : SampleRatio.Premises) (input : FixedExactDecimal) (scale : DecimalScale) :
    ∃ (s : Slice U64) (one : SampleRatioCompose.Divisor),
      core.num.nonzero.NonZero.get SampleRatioCompose.divisorWord one = ok 1#u128 ∧
      wordsValue s.val = wordsValue input.coefficient.val ∧ s.val.length ≤ 4 ∧
      fixed_sqrt.decimal_sqrt input scale =
        fixed_sqrt.sample_ratio.sample_ratio s one
          (core.convert.num.FromI128I64.from input.exponent) scale := by
  obtain ⟨u, usedRun, trimmed⟩ :=
    AggregateDecimalDownshift.used_correct p.prepare.2.1 (Array.to_slice input.coefficient)
  have range : u ≤ (Array.to_slice input.coefficient).length := trimmed.1
  obtain ⟨s, indexRun, sVal, _⟩ := checked
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨u⟩
      (Array.to_slice input.coefficient) range)
  change s.val = (Array.to_slice input.coefficient).val.slice 0 u.val at sVal
  rw [List.slice_zero_j] at sVal
  have sliceVal : (Array.to_slice input.coefficient).val = input.coefficient.val := by
    simp [Array.to_slice]
  have sValue : wordsValue s.val = wordsValue input.coefficient.val := by
    rw [sVal, trimmed.value, sliceVal]
  have sLen : s.val.length ≤ 4 := by
    have four : input.coefficient.val.length = 4 := input.coefficient.property
    rw [sVal, List.length_take, sliceVal]
    exact (Nat.min_le_right _ _).trans (le_of_eq four)
  obtain ⟨one, made, getOne⟩ := p.nonzero.wrap 1#u128 (by decide)
  have minRun : core.num.nonzero.NonZeroU128NonZeroU128Inner.MIN = ok one := by
    unfold core.num.nonzero.NonZeroU128NonZeroU128Inner.MIN
    simp only [made, Std.bind_ok, core.option.Option.unwrap]
    rfl
  refine ⟨s, one, getOne, sValue, sLen, ?_⟩
  have indexRun' : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeToUsizeSlice U64) (Array.to_slice input.coefficient)
      ⟨u⟩ = ok s := indexRun
  unfold fixed_sqrt.decimal_sqrt
  simp only [lift, usedRun, core.array.Array.index, core.ops.index.IndexSlice, indexRun',
    minRun, Std.bind_ok]

theorem magnitude_value (x : DivisionSpec.FixedExactDecimal) :
    DivisionSpec.coefficientValue x.coefficient = wordsValue x.coefficient.val := rfl

theorem exponent_lt {x : FixedExactDecimal} (fits : Fits 76 (exactValue x))
    (nonzero : wordsValue x.coefficient.val ≠ 0) : x.exponent.val < 76 := by
  unfold exactValue at fits
  rw [DivisionProof.decimalValue_eq] at fits
  refine DecimalStorage.exponent_lt ?_ fits
  rw [magnitude_value]
  split <;> omega

theorem traced (p : SampleRatio.Premises) :
    ∀ (input : DivisionSpec.FixedExactDecimal) (scale : DecimalScale), scale.val ≤ 38 →
      Fits 76 (exactValue input) →
      ∃ out, fixed_sqrt.decimal_sqrt input scale = .ok out ∧
        SampleRatioCompose.nearestAtScale
          (SampleRatioScalingSpec.numerator (wordsValue input.coefficient.val) (shift input scale))
          (SampleRatioScalingSpec.denominator 1 (shift input scale)) (-(scale.val : Int)) out := by
  intro input scale scaleBound fits
  obtain ⟨s, one, getOne, sValue, sLen, call⟩ := arguments p input scale
  have eVal : (core.convert.num.FromI128I64.from input.exponent).val = input.exponent.val :=
    core.convert.num.FromI128I64.from_val_eq _
  have inputs : Inputs s (core.convert.num.FromI128I64.from input.exponent) scale := by
    refine ⟨scaleBound, ?_, fun nonzero => ?_, ?_⟩
    · rw [eVal]; scalar_tac
    · have := exponent_lt fits (sValue ▸ nonzero)
      omega
    · have usize : 4294967295 ≤ Usize.max := by
        rcases Usize.bounds_eq with eq | eq
        · rw [eq, U32.max_eq]
        · rw [eq, U64.max_eq]; decide
      omega
  obtain ⟨out, run, correct⟩ :=
    SampleRatio.traced p s one 1#u128 _ scale getOne inputs
  refine ⟨out, call.trans run, ?_⟩
  have shiftEq : SampleRatioScalingSpec.shift
      (core.convert.num.FromI128I64.from input.exponent) scale = shift input scale := by
    unfold SampleRatioScalingSpec.shift shift
    rw [eVal]
  rw [sValue, shiftEq] at correct
  exact correct

theorem statement (p : SampleRatio.Premises) : targetAtScale fixed_sqrt.decimal_sqrt := by
  intro input scale hs fits
  obtain ⟨out, run, correct⟩ := traced p input scale hs fits
  exact ⟨out, run, SampleRatioCompose.correctAtScale correct⟩

/-- Premises of the boundary statement: those of `sample_ratio`, decimal padding
removal and `bool::then_some`. -/
structure Premises : Prop where
  ratio : SampleRatio.Premises
  padding : SumGroupsSpec.Padding
  thenSome : ∀ (b : Bool) (v : DivisionSpec.FixedExactDecimal),
    core.bool.Bool.then_some b v = ok (if b then some v else none)

theorem unsigned_value (x : DivisionSpec.FixedExactDecimal) (positive : x.negative = false) :
    DivisionSpec.exactValue x =
      (wordsValue x.coefficient.val : ℚ) * (10 : ℚ) ^ x.exponent.val := by
  unfold DivisionSpec.exactValue DivisionSpec.decimalValue
  rw [positive, magnitude_value]
  simp only [Bool.false_eq_true, ite_false]
  split
  · rename_i zero
    have vanishes : (wordsValue x.coefficient.val : ℚ) = 0 := by exact_mod_cast zero
    rw [vanishes, zero_mul]
  · push_cast; rfl

theorem zero_value (x : DivisionSpec.FixedExactDecimal)
    (zero : DivisionSpec.coefficientValue x.coefficient = 0) : DivisionSpec.exactValue x = 0 := by
  unfold DivisionSpec.exactValue DivisionSpec.decimalValue
  rw [zero]
  simp

theorem traced_boundary (p : Premises) :
    ∀ (value : DivisionSpec.FixedExactDecimal) (scale : DecimalScale), scale.val ≤ 38 →
      Fits 76 (exactValue value) →
      ∃ accepted, fixed_sqrt.NonnegativeRadicand.new value = .ok accepted ∧
        match accepted with
        | none => DivisionSpec.exactValue value < 0
        | some input => 0 ≤ DivisionSpec.exactValue value ∧
            ∃ reduced out,
              fixed_sqrt.NonnegativeRadicand.without_padding input = .ok reduced ∧
              fixed_sqrt.decimal_sqrt reduced scale = .ok out ∧
              ∃ a b : Nat, 0 < b ∧
                (a : ℚ) / b * ((10 : ℚ) ^ (-(scale.val : Int))) ^ 2 = DivisionSpec.exactValue value ∧
                SampleRatioCompose.nearestAtScale a b (-(scale.val : Int)) out := by
  intro value scale scaleBound fits
  have root : ∀ input : DivisionSpec.FixedExactDecimal,
      Fits 76 (exactValue input) →
      (input.negative = false ∨ DivisionSpec.coefficientValue input.coefficient = 0) →
      ∃ reduced out,
        fixed_sqrt.NonnegativeRadicand.without_padding input = .ok reduced ∧
        fixed_sqrt.decimal_sqrt reduced scale = .ok out ∧
        ∃ a b : Nat, 0 < b ∧
          (a : ℚ) / b * ((10 : ℚ) ^ (-(scale.val : Int))) ^ 2 = DivisionSpec.exactValue input ∧
          SampleRatioCompose.nearestAtScale a b (-(scale.val : Int)) out := by
    intro input fits domain
    obtain ⟨reduced, logical⟩ := SumGroups.padding p.padding input
    obtain ⟨out, run, correct⟩ := traced p.ratio reduced scale scaleBound (logical.exact ▸ fits)
    have wrapper : fixed_sqrt.NonnegativeRadicand.without_padding input = .ok reduced := by
      unfold fixed_sqrt.NonnegativeRadicand.without_padding
      rw [logical.call, Std.bind_ok]
    refine ⟨reduced, out, wrapper, run, _, _, ?_, ?_, correct⟩
    · unfold SampleRatioScalingSpec.denominator
      exact Nat.mul_pos Nat.one_pos (Nat.pow_pos (by decide))
    · have identity := radicand (wordsValue reduced.coefficient.val) reduced.exponent.val scale.val
      change _ = (wordsValue reduced.coefficient.val : ℚ) * (10 : ℚ) ^ reduced.exponent.val
        at identity
      unfold shift
      rw [identity, ← logical.exact]
      rcases domain with positive | zero
      · exact (unsigned_value reduced (logical.sign.trans positive)).symm
      · have same : reduced = input := logical.zero zero
        rw [same, zero_value input zero, ← magnitude_value, zero]
        simp
  cases negative : value.negative with
  | false =>
    refine ⟨some value, ?_, ?_, root value fits (Or.inl negative)⟩
    · unfold fixed_sqrt.NonnegativeRadicand.new
      simp only [negative, Bool.false_eq_true, ite_false, Std.bind_ok, p.thenSome, ite_true]
    · rw [unsigned_value value negative]
      positivity
  | true =>
    by_cases zero : DivisionSpec.coefficientValue value.coefficient = 0
    · refine ⟨some value, ?_, ?_, root value fits (Or.inr zero)⟩
      · unfold fixed_sqrt.NonnegativeRadicand.new
        simp only [negative, ite_true, DivisionProof.is_zero_correct, zero, decide_true, Std.bind_ok,
          p.thenSome]
      · rw [zero_value value zero]
    · refine ⟨none, ?_, ?_⟩
      · unfold fixed_sqrt.NonnegativeRadicand.new
        simp only [negative, ite_true, DivisionProof.is_zero_correct, zero, decide_false, Std.bind_ok,
          p.thenSome, Bool.false_eq_true, ite_false]
      · change DivisionSpec.exactValue value < 0
        unfold DivisionSpec.exactValue DivisionSpec.decimalValue
        rw [negative]
        have pos : 0 < DivisionSpec.coefficientValue value.coefficient := Nat.pos_of_ne_zero zero
        simp only [ite_true]
        split
        · omega
        · have power : (0 : ℚ) < (10 : ℚ) ^ value.exponent.val := by positivity
          have coefficient : ((-(DivisionSpec.coefficientValue value.coefficient : Int) : Int) : ℚ) < 0 := by
            exact_mod_cast (by omega : -(DivisionSpec.coefficientValue value.coefficient : Int) < 0)
          exact mul_neg_of_neg_of_pos coefficient power

theorem boundary (p : Premises) : boundaryAtScale := by
  intro value scale hs fits
  obtain ⟨input, call, result⟩ := traced_boundary p value scale hs fits
  refine ⟨input, call, ?_⟩
  cases input with
  | none => exact result
  | some _ =>
    obtain ⟨sign, reduced, out, strip, run, a, b, pos, eq, correct⟩ := result
    exact ⟨sign, reduced, out, strip, run, a, b, pos, eq, SampleRatioCompose.correctAtScale correct⟩

#print axioms statement
#print axioms boundary

end Feelite.DecimalSqrt
