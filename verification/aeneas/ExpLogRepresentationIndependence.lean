import TranscendentalIntervalKernelBoundary
import ExpLogAccuracySpec
import ExpLogKernelPremises
import ExpLogKernelInputs
import Mathlib.Algebra.Order.Floor.Semifield

/-!
`decimal_exp` and `decimal_log` return the same result for every stored representation of
one decimal value. For `decimal_exp` the guards, the sign and the scaled input depend only
on the value; for `decimal_log` the decade and the mantissa do.
-/

namespace Feelite.ExpLogRepresentationIndependence

open Aeneas Aeneas.Std
open DivisionSpec (FixedExactDecimal coefficientValue exactValue decimalValue)
open DivisionProof (is_zero_correct exactValue_zero_iff)
open TranscendentalIntervalKernelCore (mag Scaled mag_mul_U_up mag_mul_U_down)
open TranscendentalIntervalKernelMath (NI U up)
open TranscendentalIntervalKernelSpec (V toNI W7)
open TranscendentalInputSpec (widened)
open ExpLogKernelPremises (discardContracts)
open feelite_decnum
open feelite_decnum.fixed_exp_log

open ExpLogKernelInputs

private theorem ceil_div (c t : ℕ) (ht : 0 < t) : ⌈(c : ℝ) / (t : ℝ)⌉₊ = up c t := by
  have tR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have split := Nat.div_add_mod c t
  unfold up
  by_cases h : c % t = 0
  · rw [ite_eq_left h, add_zero]
    have exact : c = t * (c / t) := by omega
    have cast : (c : ℝ) / (t : ℝ) = ((c / t : ℕ) : ℝ) := by
      rw [div_eq_iff tR.ne']
      exact_mod_cast exact.trans (Nat.mul_comm _ _)
    rw [cast, Nat.ceil_natCast]
  · rw [ite_eq_right h]
    have rem : c % t < t := Nat.mod_lt c ht
    rw [Nat.ceil_eq_iff (Nat.add_one_ne_zero (c / t))]
    constructor
    · rw [Nat.add_sub_cancel, lt_div_iff₀ tR]
      have : c / t * t < c :=
        calc c / t * t = t * (c / t) := Nat.mul_comm _ _
          _ < t * (c / t) + c % t := Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero h)
          _ = c := split
      exact_mod_cast this
    · rw [div_le_iff₀ tR]
      have : c ≤ (c / t + 1) * t :=
        calc c = t * (c / t) + c % t := split.symm
          _ ≤ t * (c / t) + t := Nat.add_le_add_left rem.le _
          _ = (c / t + 1) * t := by ring
      exact_mod_cast this

/-- Both endpoints of a scaled input are the floor and the ceiling of the value in grid
units. -/
private theorem scaled_canonical {c : ℕ} {e : ℤ} {x : NI} (h : Scaled c e x) :
    x.lo = ⌊mag c e * (U : ℝ)⌋₊ ∧ x.hi = ⌈mag c e * (U : ℝ)⌉₊ := by
  rcases h with ⟨he, lo, hi⟩ | ⟨he, lo, hi⟩
  · rw [mag_mul_U_up he, Nat.floor_natCast, Nat.ceil_natCast, hi, lo]
    exact ⟨rfl, rfl⟩
  · have t0 : 0 < 10 ^ (-(100 + e)).toNat := by positivity
    have tR : (0 : ℝ) < ((10 ^ (-(100 + e)).toNat : ℕ) : ℝ) := by exact_mod_cast t0
    have q : mag c e * (U : ℝ) = (c : ℝ) / ((10 ^ (-(100 + e)).toNat : ℕ) : ℝ) := by
      rw [eq_div_iff tR.ne']
      exact mag_mul_U_down he
    rw [q, Nat.floor_div_eq_div, ceil_div c _ t0]
    exact ⟨lo, hi⟩

private theorem array_ext {a b : W7} (h : V a = V b) : a = b := by
  unfold V at h
  apply Aeneas.Std.Array.ext
  exact DivisionProof.wordsValue_injective (a.property.trans b.property.symm) h

private theorem interval_ext {i j : Interval} (lo : V i.lo = V j.lo) (hi : V i.hi = V j.hi) :
    i = j := by
  cases i
  cases j
  simp only [Interval.mk.injEq]
  exact ⟨array_ext lo, array_ext hi⟩

theorem expSame : ExpLogAccuracySpec.ExpSame := by
  intro align comparison divideWord mulAdd firstMut absDiff x y s same
  by_cases zero : coefficientValue x.coefficient = 0
  · have zeroY : coefficientValue y.coefficient = 0 :=
      (exactValue_zero_iff y).mp (same ▸ (exactValue_zero_iff x).mpr zero)
    simp only [decimal_exp, is_zero_correct, zero, zeroY, decide_true, Std.bind_ok, ite_true]
  have nonzeroY : coefficientValue y.coefficient ≠ 0 := fun h =>
    zero ((exactValue_zero_iff x).mp (same.symm ▸ (exactValue_zero_iff y).mpr h))
  have posX : 0 < mag (coefficientValue x.coefficient) x.exponent.val := by
    have : (0 : ℝ) < (coefficientValue x.coefficient : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero zero
    unfold mag
    positivity
  have posY : 0 < mag (coefficientValue y.coefficient) y.exponent.val := by
    have : (0 : ℝ) < (coefficientValue y.coefficient : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero nonzeroY
    unfold mag
    positivity
  have real : ((exactValue x : ℚ) : ℝ) = ((exactValue y : ℚ) : ℝ) := by rw [same]
  rw [exactValue_cast, exactValue_cast] at real
  have sign : x.negative = y.negative := by
    cases hx : x.negative <;> cases hy : y.negative <;> simp only [hx, hy] at real ⊢ <;>
      simp only [Bool.false_eq_true, ite_false, ite_true] at real <;> linarith
  have magnitude : mag (coefficientValue x.coefficient) x.exponent.val =
      mag (coefficientValue y.coefficient) y.exponent.val := by
    rw [sign] at real
    cases hy : y.negative <;> simp only [hy, Bool.false_eq_true, ite_false, ite_true] at real <;>
      linarith
  have compareFour := TranscendentalIntervalGuard.compareFour_of_comparison comparison
  have guard := TranscendentalIntervalGuard.guardOfReading mulAdd compareFour firstMut absDiff
    (fun it start _ => align.rPosition it start)
  obtain ⟨cmpX, runX, orderX⟩ := guard x zero
  obtain ⟨cmpY, runY, orderY⟩ := guard y nonzeroY
  have guardX : (cmpX ≥ 0#i8) ↔ 100 ≤ mag (coefficientValue x.coefficient) x.exponent.val :=
    orderX.trans (guard_cast _ _)
  have guardY : (cmpY ≥ 0#i8) ↔ 100 ≤ mag (coefficientValue y.coefficient) y.exponent.val :=
    orderY.trans (guard_cast _ _)
  by_cases large : cmpX ≥ 0#i8
  · have largeY : cmpY ≥ 0#i8 := guardY.mpr (magnitude ▸ guardX.mp large)
    simp only [decimal_exp, is_zero_correct, decide_eq_false zero, decide_eq_false nonzeroY,
      Bool.false_eq_true, ite_false, runX, runY, Std.bind_ok, ite_eq_left large,
      ite_eq_left largeY, sign]
  · have smallY : ¬ cmpY ≥ 0#i8 := fun h => large (guardX.mpr (magnitude ▸ guardY.mp h))
    have belowX := lt_of_not_ge (mt guardX.mpr large)
    have belowY := lt_of_not_ge (mt guardY.mpr smallY)
    obtain ⟨wx, copyX, valueX⟩ := TranscendentalInput.coefficient_correct x
    obtain ⟨wy, copyY, valueY⟩ := TranscendentalInput.coefficient_correct y
    have drop := discardContracts align divideWord
    obtain ⟨ix, scaleX, shapeX⟩ := scaled_input_correct drop align x wx valueX belowX
    obtain ⟨iy, scaleY, shapeY⟩ := scaled_input_correct drop align y wy valueY belowY
    obtain ⟨loX, hiX⟩ := scaled_canonical shapeX
    obtain ⟨loY, hiY⟩ := scaled_canonical shapeY
    have equal : ix = iy := by
      refine interval_ext ?_ ?_
      · exact loX.trans ((congrArg (fun m => ⌊m * (U : ℝ)⌋₊) magnitude).trans loY.symm)
      · exact hiX.trans ((congrArg (fun m => ⌈m * (U : ℝ)⌉₊) magnitude).trans hiY.symm)
    simp only [decimal_exp, is_zero_correct, decide_eq_false zero, decide_eq_false nonzeroY,
      Bool.false_eq_true, ite_false, runX, runY, Std.bind_ok, ite_eq_right large,
      ite_eq_right smallY, copyX, copyY, Std.lift, convert_exponent, scaleX, scaleY, equal, sign]

/-- A coefficient of `d` digits at exponent `e` lies in the decade `e + d - 1`. -/
private theorem window {c d : ℕ} (e : ℤ) (low : 10 ^ (d - 1) ≤ c) (high : c < 10 ^ d)
    (one : 1 ≤ d) :
    (10 : ℝ) ^ (e + d - 1) ≤ mag c e ∧ mag c e < (10 : ℝ) ^ (e + d) := by
  have ten : (10 : ℝ) ≠ 0 := by norm_num
  have pos : (0 : ℝ) < (10 : ℝ) ^ e := by positivity
  have lowR : (10 : ℝ) ^ (d - 1) ≤ (c : ℝ) := by exact_mod_cast low
  have highR : (c : ℝ) < (10 : ℝ) ^ d := by exact_mod_cast high
  have lowE : e + (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) + e := by omega
  have highE : e + (d : ℤ) = ((d : ℕ) : ℤ) + e := by omega
  unfold mag
  rw [lowE, highE, zpow_add₀ ten, zpow_add₀ ten, zpow_natCast, zpow_natCast]
  exact ⟨mul_le_mul_of_nonneg_right lowR pos.le, mul_lt_mul_of_pos_right highR pos⟩

private theorem decade_same {c₁ c₂ d₁ d₂ : ℕ} {e₁ e₂ : ℤ}
    (w₁ : (10 : ℝ) ^ (e₁ + d₁ - 1) ≤ mag c₁ e₁ ∧ mag c₁ e₁ < (10 : ℝ) ^ (e₁ + d₁))
    (w₂ : (10 : ℝ) ^ (e₂ + d₂ - 1) ≤ mag c₂ e₂ ∧ mag c₂ e₂ < (10 : ℝ) ^ (e₂ + d₂))
    (same : mag c₁ e₁ = mag c₂ e₂) : e₁ + (d₁ : ℤ) = e₂ + d₂ := by
  have one : (1 : ℝ) ≤ 10 := by norm_num
  rcases lt_trichotomy (e₁ + (d₁ : ℤ)) (e₂ + d₂) with h | h | h
  · have step : (10 : ℝ) ^ (e₁ + (d₁ : ℤ)) ≤ (10 : ℝ) ^ (e₂ + (d₂ : ℤ) - 1) :=
      zpow_le_zpow_right₀ one (by omega)
    linarith [w₁.2, w₂.1]
  · exact h
  · have step : (10 : ℝ) ^ (e₂ + (d₂ : ℤ)) ≤ (10 : ℝ) ^ (e₁ + (d₁ : ℤ) - 1) :=
      zpow_le_zpow_right₀ one (by omega)
    linarith [w₁.1, w₂.2]

private theorem numerator (c d : ℕ) (e : ℤ) (hd : d ≤ 101) :
    ((c * 10 ^ (101 - d) : ℕ) : ℝ) = mag c e * (10 : ℝ) ^ (101 - (e + d)) := by
  have sum : e + (101 - (e + (d : ℤ))) = ((101 - d : ℕ) : ℤ) := by omega
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  unfold mag
  rw [mul_assoc, ← zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0), sum, zpow_natCast]

/-- The steps of `log_interval` before its first branch. -/
private theorem log_prefix (align : SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted)
    (digits : LogIntervalKernelSpec.Digits decimal_limb.Uint256.digits) (x : FixedExactDecimal)
    (nonzero : coefficientValue x.coefficient ≠ 0) :
    ∃ (w : W7) (d64 : I64) (a D shift : I128) (m : Interval) (d : ℕ),
      interval_coefficient x = .ok w ∧
      decimal_limb.Uint256.digits x.coefficient = .ok d64 ∧
      (core.convert.num.FromI128I64.from x.exponent + core.convert.num.FromI128I64.from d64 :
        Result I128) = .ok a ∧
      (a - 1#i128 : Result I128) = .ok D ∧
      (1#i128 - core.convert.num.FromI128I64.from d64 : Result I128) = .ok shift ∧
      scaled_input w shift = .ok m ∧
      D.val = x.exponent.val + d - 1 ∧
      V m.lo = coefficientValue x.coefficient * 10 ^ (101 - d) ∧ V m.hi = V m.lo ∧
      d ≤ 101 ∧
      (10 : ℝ) ^ (x.exponent.val + d - 1) ≤
        mag (coefficientValue x.coefficient) x.exponent.val ∧
      mag (coefficientValue x.coefficient) x.exponent.val < (10 : ℝ) ^ (x.exponent.val + d) := by
  obtain ⟨w, copy, value⟩ := TranscendentalInput.coefficient_correct x
  change V w = coefficientValue x.coefficient at value
  obtain ⟨d64, count, positive, low, high⟩ := digits x.coefficient nonzero
  have cast : ((d64.val.toNat : ℕ) : ℤ) = d64.val := Int.toNat_of_nonneg (by omega)
  have one : 1 ≤ d64.val.toNat := by omega
  have small : d64.val.toNat ≤ 78 :=
    digits_bound (DivisionCorePremises.coefficientValue_lt x.coefficient) low
  have fits : d64.val.toNat ≤ 101 := small.trans (by decide)
  obtain ⟨a, D, shift, sum, decade, places, decadeValue, shiftValue, _⟩ :=
    decade_arithmetic x.exponent d64 positive (by omega)
  have exponent : (100 + shift.val).toNat = 101 - d64.val.toNat := by rw [shiftValue]; omega
  obtain ⟨_, bound, _, _, _⟩ := LogIntervalKernelPipe.mantissa_facts one low high fits
  have capacity : 10 * U < TranscendentalIntervalKernelSpec.cap := by
    unfold U TranscendentalIntervalKernelSpec.cap DivisionCorePremises.radix
    decide +kernel
  obtain ⟨m, scale, lo, hi⟩ := TranscendentalIntervalScale.scaleUp align w shift
    (by rw [shiftValue]; omega) (by rw [shiftValue]; omega)
    (by rw [exponent, value]; exact bound.trans capacity)
  rw [exponent, value] at lo
  obtain ⟨lower, upper⟩ := window x.exponent.val low high one
  exact ⟨w, d64, a, D, shift, m, d64.val.toNat, copy, count, sum, decade, places, scale,
    by rw [cast]; exact decadeValue, lo, hi, fits, lower, upper⟩

theorem logSame : ExpLogAccuracySpec.LogSame := by
  intro align digits x y s nonzero positiveX positiveY same
  have real : ((exactValue x : ℚ) : ℝ) = ((exactValue y : ℚ) : ℝ) := by rw [same]
  rw [exactValue_cast, exactValue_cast, positiveX, positiveY] at real
  simp only [Bool.false_eq_true, ite_false] at real
  have nonzeroY : coefficientValue y.coefficient ≠ 0 := fun h =>
    nonzero ((exactValue_zero_iff x).mp (same.symm ▸ (exactValue_zero_iff y).mpr h))
  obtain ⟨wx, dx64, ax, Dx, shiftX, mx, dx, copyX, countX, sumX, decadeX, placesX, scaleX,
    decadeValueX, loX, hiX, fitsX, lowerX, upperX⟩ := log_prefix align digits x nonzero
  obtain ⟨wy, dy64, ay, Dy, shiftY, my, dy, copyY, countY, sumY, decadeY, placesY, scaleY,
    decadeValueY, loY, hiY, fitsY, lowerY, upperY⟩ := log_prefix align digits y nonzeroY
  have position := decade_same ⟨lowerX, upperX⟩ ⟨lowerY, upperY⟩ real
  have decade : Dx = Dy := by
    rw [IScalar.eq_equiv, decadeValueX, decadeValueY, position]
  have lo : V mx.lo = V my.lo := by
    have cast : ((V mx.lo : ℕ) : ℝ) = ((V my.lo : ℕ) : ℝ) := by
      rw [loX, loY, numerator _ _ x.exponent.val fitsX, numerator _ _ y.exponent.val fitsY,
        real, position]
    exact_mod_cast cast
  have mantissa : mx = my := interval_ext lo (hiX.trans (lo.trans hiY.symm))
  have interval : log_interval x = log_interval y := by
    simp only [log_interval, positive_decimal.PositiveDecimal.get, Std.bind_ok, Std.lift,
      copyX, copyY, countX, countY, sumX, sumY, decadeX, decadeY, placesX, placesY, scaleX,
      scaleY, decade, mantissa]
  simp only [decimal_log, interval]

#print axioms expSame
#print axioms logSame

end Feelite.ExpLogRepresentationIndependence
