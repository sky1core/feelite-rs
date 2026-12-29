import DecimalVariance
import StoredRoot

namespace Feelite.RootTick

open Aeneas Aeneas.Std Result
open DivisionCorePremises (wordsValue)
open DivisionSpec (exactValue decimalValue FixedExactDecimal)
open feelite_decnum
open feelite_decnum.fixed_sqrt.sample_ratio
open SampleRatioCompose (onGrid outsideRange nearestAtScale)
open MeanQuotientRunSpec (word Divisor)
open SampleRatioScalingSpec (numerator denominator shift)

theorem ratio (arithmetic : SampleRatioLeaves.Arithmetic)
    (words : Slice U64) (n : Divisor) (d : U64) (e : I128) (scale : DecimalScale)
    (get : core.num.nonzero.NonZero.get word n = ok d) (inputs : SampleRatioSpec.Inputs words e scale) :
    let a := numerator (wordsValue words.val) (shift e scale)
    let b := denominator d.val (shift e scale)
    ∃ out, sample_ratio words n e scale = ok out ∧
      nearestAtScale a b (-(scale.val : ℤ)) out ∧
      (¬ onGrid a b → ¬ outsideRange a b →
        ∃ (y : FixedExactDecimal) (k : ℕ), out = .Ok y ∧ k < 10 ^ 76 ∧
          exactValue y = decimalValue k (-(scale.val : ℤ))) := by
  let p := SampleRatioLeaves.premises arithmetic
  have dpos : 0 < d.val := by
    obtain ⟨v, gv, nz⟩ := p.mean.nonzero.positive n
    rw [get, Result.ok.injEq] at gv
    subst v
    exact Nat.pos_of_ne_zero nz
  let a := numerator (wordsValue words.val) (shift e scale)
  let b := denominator d.val (shift e scale)
  have pos : 0 < b := Nat.mul_pos dpos (Nat.pow_pos (by decide))
  obtain ⟨out, run, trace⟩ := SampleRatio.traced p words n d e scale get inputs
  refine ⟨out, run, trace, fun off inside => ?_⟩
  obtain ⟨correct, nearest⟩ := trace.2 inside
  by_cases finite : SquareRootStorageDecisionSpec.FiniteRoot a b
  · obtain ⟨k, near, stored⟩ := correct.1 finite
    have bound := DecimalRoot.nearest_below_range pos near off inside
    cases out with
    | Ok y => exact ⟨y, k, rfl, bound, stored⟩
    | Err err =>
      cases err
      exact (stored (SampleRatioScaledTail.fits_small bound (by have := inputs.scale; omega)
        (by omega))).elim
  · obtain ⟨k, y, call, near, stored⟩ := nearest finite
    exact ⟨y, k, call, DecimalRoot.nearest_below_range pos near off inside, stored⟩

open DecimalStorage (Fits)

theorem storage {s k : ℕ} {q : ℚ} (hs : s ≤ 38)
    (bound : k < 10 ^ 76) (value : q = decimalValue k (-(s : ℤ))) :
    Fits 76 q ∧ |q| < (10 : ℚ) ^ (76 - (s : ℤ)) := by
  rw [DivisionProof.decimalValue_eq] at value
  refine ⟨⟨k, s, by simpa using bound, by omega, value⟩, ?_⟩
  rw [value, Int.cast_natCast, abs_of_nonneg (by positivity), sub_eq_add_neg,
    zpow_add₀ (by decide : (10 : ℚ) ≠ 0)]
  apply mul_lt_mul_of_pos_right _ (by positivity)
  rw [show (76 : ℤ) = ((76 : ℕ) : ℤ) from rfl, zpow_natCast]
  exact_mod_cast bound

private theorem off {a b s : ℕ} {q : ℚ} (pos : 0 < b)
    (identity : (a : ℚ) / b * ((10 : ℚ) ^ (-(s : ℤ))) ^ 2 = q)
    (miss : ¬ ∃ k : ℕ, q = (decimalValue k (-(s : ℤ))) ^ 2) : ¬ onGrid a b := by
  rintro ⟨k, eq⟩
  apply miss
  refine ⟨k, ?_⟩
  rw [← identity, eq, Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ (by positivity),
    DivisionProof.decimalValue_eq, Int.cast_natCast, mul_pow]

private theorem magnitude (v : FixedExactDecimal) (pos : 0 ≤ exactValue v) :
    (wordsValue v.coefficient.val : ℚ) * (10 : ℚ) ^ v.exponent.val = exactValue v := by
  rw [← abs_of_nonneg pos]
  unfold exactValue
  rw [DivisionProof.decimalValue_eq, abs_mul, abs_of_pos (by positivity : 0 < (10 : ℚ) ^ v.exponent.val)]
  cases v.negative <;>
    simp [DecimalSqrt.magnitude_value, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℚ) ≤ _)]

theorem sqrt (arithmetic : SampleRatioLeaves.Arithmetic)
    (x : FixedExactDecimal) (scale : DecimalScale)
    (hs : scale.val ≤ 38) (fits : Fits 76 (exactValue x)) (pos : 0 ≤ exactValue x)
    (miss : ¬ ∃ k : ℕ, exactValue x = (decimalValue k (-(scale.val : ℤ))) ^ 2) :
    ∃ r y, fixed_sqrt.NonnegativeRadicand.without_padding x = ok r ∧
      fixed_sqrt.decimal_sqrt r scale = ok (.Ok y) ∧ Fits 76 (exactValue y) ∧
      |exactValue y| < (10 : ℚ) ^ (76 - (scale.val : ℤ)) := by
  obtain ⟨r, w, n, _, reduce, value, get, width, same, call, _⟩ :=
    StoredRoot.inputs (SampleRatioLeaves.premises arithmetic)
      (MeanGrouping.padding arithmetic.shared) x scale fits
  let e := core.convert.num.FromI128I64.from r.exponent
  have ev : e.val = r.exponent.val := core.convert.num.FromI128I64.from_val_eq _
  have inputs : SampleRatioSpec.Inputs w e scale := by
    refine ⟨hs, ?_, fun nonzero => ?_, ?_⟩
    · rw [ev]; scalar_tac
    · have := DecimalSqrt.exponent_lt (value ▸ fits) (same ▸ nonzero)
      omega
    · rcases Usize.bounds_eq with h | h
      · rw [h, U32.max_eq]; omega
      · rw [h, U64.max_eq]; omega
  let a := numerator (wordsValue w.val) (shift e scale)
  let b := denominator 1 (shift e scale)
  have hp : 0 < b := Nat.mul_pos Nat.one_pos (Nat.pow_pos (by decide))
  have identity : (a : ℚ) / b * ((10 : ℚ) ^ (-(scale.val : ℤ))) ^ 2 = exactValue x := by
    unfold a b shift
    rw [same, ev, DecimalSqrt.radicand, ← value]
    exact magnitude r (value ▸ pos)
  obtain ⟨out, run, _, valid⟩ := ratio arithmetic w n 1#u64 e scale get inputs
  obtain ⟨y, k, rfl, limit, result⟩ :=
    valid (off hp identity miss) (DecimalRoot.fits_range hs hp fits identity)
  exact ⟨r, y, reduce, call.trans run, storage hs limit result⟩

theorem deviation (arithmetic : SampleRatioLeaves.Arithmetic)
    {xs words n d e} (encoded : DecimalVariance.Encoded xs words n d e)
    (scale : DecimalScale) (hs : scale.val ≤ 38)
    (miss : ¬ ∃ k : ℕ, SampleVarianceMomentSpec.variance xs = (decimalValue k (-(scale.val : ℤ))) ^ 2) :
    let a := numerator (wordsValue words.val) (shift e scale)
    let b := denominator d.val (shift e scale)
    if b * (2 * 10 ^ 76 - 1) ^ 2 ≤ 4 * a then
      sample_ratio words n e scale = ok (.Err .CoefficientOverflow)
    else
      ∃ y, sample_ratio words n e scale = ok (.Ok y) ∧ Fits 76 (exactValue y) ∧
        |exactValue y| < (10 : ℚ) ^ (76 - (scale.val : ℤ)) := by
  obtain ⟨hp, identity, _⟩ := DecimalVariance.sample arithmetic encoded scale hs
  obtain ⟨out, run, trace, valid⟩ :=
    ratio arithmetic words n d e scale encoded.get ⟨hs, encoded.lower, encoded.upper, encoded.length⟩
  have outsideGrid := off hp identity miss
  dsimp only
  split
  · rename_i wide
    exact run.trans (congrArg ok (trace.1 ⟨outsideGrid, wide⟩))
  · rename_i small
    obtain ⟨y, k, rfl, limit, value⟩ := valid outsideGrid (fun h => small h.2)
    exact ⟨y, run, storage hs limit value⟩

end Feelite.RootTick

#print axioms Feelite.RootTick.ratio
#print axioms Feelite.RootTick.sqrt
#print axioms Feelite.RootTick.deviation
