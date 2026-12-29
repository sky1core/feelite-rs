import DecimalModuloFinalStatementTypes
import Mathlib.Tactic

namespace Feelite.DecimalModuloChecks

open Aeneas.Std
open Feelite.DecimalModuloSpec
open Feelite.DecimalModuloFinalStatementTypes (storedFits)

private def decimal (coefficient : Nat) (exponent : Int) (negative : Bool)
    (_coefficientFits : coefficient < 2 ^ 256 := by decide)
    (exponentFits : -(2 ^ 63 : Int) ≤ exponent ∧ exponent < (2 ^ 63 : Int) := by decide) :
    FixedExactDecimal :=
  let word (shift : Nat) :=
    U64.ofNatCore (coefficient / 2 ^ shift % 2 ^ 64) (Nat.mod_lt _ (by decide))
  ⟨Array.from [word 0, word 64, word 128, word 192] rfl,
    I64.ofIntCore exponent exponentFits, negative⟩

private def remainder (a b : FixedExactDecimal) : ℚ :=
  requiredRemainder (exactValue a) (exactValue b)

private def zero := decimal 0 0 false
private def one := decimal 1 0 false
private def twelve := decimal 12 0 false
private def minusTwelve := decimal 12 0 true
private def five := decimal 5 0 false
private def minusFive := decimal 5 0 true
private def limit := (2 : Nat) ^ 256
private def maxCoefficient := decimal (2 ^ 256 - 1) 0 false

theorem dmnTable77Integers :
    remainder twelve five = 2 ∧
    remainder minusTwelve five = 3 ∧
    remainder twelve minusFive = -3 ∧
    remainder minusTwelve minusFive = -2 := by
  decide +kernel

theorem dmnTable77Decimals :
    remainder (decimal 101 (-1) false) (decimal 45 (-1) false) = 11 / 10 ∧
    remainder (decimal 101 (-1) true) (decimal 45 (-1) false) = 34 / 10 ∧
    remainder (decimal 101 (-1) false) (decimal 45 (-1) true) = - (34 / 10) ∧
    remainder (decimal 101 (-1) true) (decimal 45 (-1) true) = - (11 / 10) := by
  decide +kernel

theorem equivalentStoredRemainders :
    AllowedResult (decimal 101 (-1) false) (decimal 45 (-1) false)
      (.Ok (decimal 11 (-1) false)) ∧
    AllowedResult (decimal 101 (-1) false) (decimal 45 (-1) false)
      (.Ok (decimal 110 (-2) false)) := by
  unfold AllowedResult
  decide +kernel

theorem nonzeroRemainderSign (a b : ℚ) (hb : b ≠ 0) (hr : requiredRemainder a b ≠ 0) :
    0 < requiredRemainder a b ↔ 0 < b := by
  have factor :
      requiredRemainder a b = b * (a / b - (floorQuotient a b : ℚ)) := by
    rw [mul_sub, mul_comm b (a / b), div_mul_cancel₀ _ hb]
    rfl
  have lower : (floorQuotient a b : ℚ) ≤ a / b := Int.floor_le _
  have nonzero : a / b - (floorQuotient a b : ℚ) ≠ 0 := by
    intro h
    exact hr (by rw [factor, h, mul_zero])
  have positive : 0 < a / b - (floorQuotient a b : ℚ) :=
    lt_of_le_of_ne (sub_nonneg.mpr lower) (Ne.symm nonzero)
  rw [factor]
  exact mul_pos_iff_of_pos_right positive

theorem zeroDividend :
    remainder (decimal 0 (-9) true) minusFive = 0 ∧
    AllowedResult (decimal 0 (-9) true) minusFive (.Ok (decimal 0 15 true)) := by
  unfold AllowedResult
  decide +kernel

theorem zeroDivisor :
    AllowedResult twelve (decimal 0 9 true) (.Err .DivisionByZero) ∧
    AllowedResult zero zero (.Err .DivisionByZero) ∧
    ¬ AllowedResult twelve (decimal 0 9 true) (.Ok twelve) := by
  unfold AllowedResult
  decide +kernel

theorem equalValues :
    remainder twelve (decimal 120 (-1) false) = 0 ∧
    remainder minusTwelve (decimal 120 (-1) true) = 0 := by
  decide +kernel

theorem smallerMagnitudeAllSigns :
    remainder (decimal 2 0 false) five = 2 ∧
    remainder (decimal 2 0 true) five = 3 ∧
    remainder (decimal 2 0 false) minusFive = -3 ∧
    remainder (decimal 2 0 true) minusFive = -2 := by
  decide +kernel

theorem farApart :
    remainder (decimal 1 100 false) (decimal 3 0 false) = 1 ∧
    remainder (decimal 1 (-100) false) one = 1 / 10 ^ (100 : Nat) := by
  decide +kernel

theorem maximumCoefficient :
    coefficientValue maxCoefficient.coefficient = limit - 1 ∧
    remainder maxCoefficient (decimal 10 0 false) = 5 ∧
    AllowedResult maxCoefficient (decimal 1 90 false) (.Ok maxCoefficient) := by
  unfold AllowedResult
  decide +kernel

private theorem oneAtValue (exponent : Int)
    (h : -(2 ^ 63 : Int) ≤ exponent ∧ exponent < (2 ^ 63 : Int)) :
    exactValue (decimal 1 exponent false (by decide) h) = (10 : ℚ) ^ exponent := by
  have c : coefficientValue (decimal 1 exponent false (by decide) h).coefficient = 1 := rfl
  have e : (decimal 1 exponent false (by decide) h).exponent.val = exponent :=
    I64.ofInt_val_eq h
  unfold exactValue decimalValue
  simp only [c, e, show (decimal 1 exponent false (by decide) h).negative = false from rfl,
    Bool.false_eq_true, ite_false, Nat.cast_one, Int.cast_one, one_mul]

private theorem lowerPowerRemainder (a b : Int) (h : a < b) :
    requiredRemainder ((10 : ℚ) ^ a) ((10 : ℚ) ^ b) = (10 : ℚ) ^ a := by
  have positive : 0 < (10 : ℚ) ^ b := by positivity
  have q0 : floorQuotient ((10 : ℚ) ^ a) ((10 : ℚ) ^ b) = 0 := by
    change ⌊(10 : ℚ) ^ a / (10 : ℚ) ^ b⌋ = 0
    apply Int.floor_eq_iff.mpr
    simp only [Int.cast_zero, zero_add]
    exact ⟨by positivity, (div_lt_one positive).mpr
      (zpow_lt_zpow_right₀ (by decide) h)⟩
  simp [requiredRemainder, quotientProduct, q0]

private theorem higherPowerRemainder (a b : Int) (h : b ≤ a) :
    requiredRemainder ((10 : ℚ) ^ a) ((10 : ℚ) ^ b) = 0 := by
  have ten : (10 : ℚ) ≠ 0 := by decide
  have bp : (10 : ℚ) ^ b ≠ 0 := zpow_ne_zero _ ten
  let gap := (a - b).toNat
  have gapEq : (gap : Int) = a - b := Int.toNat_of_nonneg (by omega)
  have scaled : (10 : ℚ) ^ a = (10 : ℚ) ^ b * (10 : ℚ) ^ (gap : Int) := by
    rw [← zpow_add₀ ten, gapEq, show b + (a - b) = a by omega]
  have divEq : (10 : ℚ) ^ a / (10 : ℚ) ^ b = ((10 ^ gap : Int) : ℚ) := by
    rw [scaled, mul_div_cancel_left₀ _ bp, zpow_natCast, Int.cast_pow]
    norm_num
  have floorEq : floorQuotient ((10 : ℚ) ^ a) ((10 : ℚ) ^ b) = 10 ^ gap := by
    change ⌊(10 : ℚ) ^ a / (10 : ℚ) ^ b⌋ = 10 ^ gap
    rw [divEq, Int.floor_intCast]
  simp only [requiredRemainder, quotientProduct, floorEq]
  rw [← divEq, mul_comm, div_mul_cancel₀ _ bp, sub_self]

private def minExponent : Int := -(2 ^ 63)
private def maxExponent : Int := 2 ^ 63 - 1

theorem i64ExtremesSmallDividend :
    remainder (decimal 1 minExponent false) (decimal 1 maxExponent false) =
      exactValue (decimal 1 minExponent false) := by
  unfold remainder
  rw [oneAtValue, oneAtValue]
  exact lowerPowerRemainder minExponent maxExponent (by decide +kernel)

theorem i64ExtremesLargeDividend :
    remainder (decimal 1 maxExponent false) (decimal 1 minExponent false) = 0 := by
  unfold remainder
  rw [oneAtValue, oneAtValue]
  exact higherPowerRemainder maxExponent minExponent (by decide +kernel)

private theorem coefficientOfLowerExponent {c d e f : Int}
    (h : e ≤ f) (equal : decimalValue c e = decimalValue d f) :
    c = d * 10 ^ (f - e).toNat := by
  have gap : ((f - e).toNat : Int) = f - e := Int.toNat_of_nonneg (by omega)
  have ten : (10 : ℚ) ≠ 0 := by decide
  have shift : (10 : ℚ) ^ f = (10 : ℚ) ^ ((f - e).toNat : Int) * (10 : ℚ) ^ e := by
    rw [← zpow_add₀ ten, gap, show f - e + e = f by omega]
  unfold decimalValue at equal
  rw [shift, ← mul_assoc, zpow_natCast] at equal
  have canceled := mul_right_cancel₀ (zpow_ne_zero e ten) equal
  exact_mod_cast canceled

private theorem tooWide {c e : Int} (hn : c % 10 ≠ 0) (hc : (2 : Int) ^ 256 ≤ c) :
    ¬ FitsCoefficient (decimalValue c e) := by
  rintro ⟨d, f, bound, he⟩
  by_cases hef : e < f
  · have heq := coefficientOfLowerExponent (Int.le_of_lt hef) he.symm
    have hg : 0 < (f - e).toNat := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hg)
    rw [hk, pow_succ, ← mul_assoc] at heq
    exact hn (Int.emod_eq_zero_of_dvd ⟨d * 10 ^ k, by rw [heq, mul_comm]⟩)
  · have heq := coefficientOfLowerExponent (Int.le_of_not_gt hef) he
    have hp0 : 0 < (10 : Int) ^ (e - f).toNat := pow_pos (by decide) _
    have hp : 1 ≤ (10 : Int) ^ (e - f).toNat := by omega
    have h : c ≤ d := by
      have := mul_le_mul_of_nonneg_left hp (show 0 ≤ c by omega)
      rw [mul_one, ← heq] at this
      exact this
    have hd := Int.natAbs_of_nonneg (show 0 ≤ d by omega)
    omega

private def quotientWideA := one
private def quotientWideB := decimal (2 ^ 255) (-255) false

theorem wideQuotientCoefficient :
    remainder quotientWideA quotientWideB = 0 ∧
    FitsCoefficient (quotientProduct (exactValue quotientWideA) (exactValue quotientWideB)) ∧
    ¬ FitsCoefficient (floorQuotient (exactValue quotientWideA) (exactValue quotientWideB) : ℚ) ∧
    AllowedResult quotientWideA quotientWideB (.Ok zero) ∧
    ¬ AllowedResult quotientWideA quotientWideB (.Err .CoefficientOverflow) := by
  have q : (floorQuotient (exactValue quotientWideA) (exactValue quotientWideB) : ℚ) =
      decimalValue (5 ^ 255) 0 := by decide +kernel
  have p : FitsCoefficient (quotientProduct (exactValue quotientWideA) (exactValue quotientWideB)) :=
    ⟨1, 0, by decide, by decide +kernel⟩
  have w : ¬ FitsCoefficient
      (floorQuotient (exactValue quotientWideA) (exactValue quotientWideB) : ℚ) := by
    rw [q]
    exact tooWide (by decide) (by decide)
  exact ⟨by decide +kernel, p, w, by unfold AllowedResult; decide +kernel,
    fun err => err.2 ⟨0, 0, by decide, by decide +kernel⟩⟩

private def productWideB := decimal (2 ^ 255 - 1) 0 true

theorem wideProductCoefficient :
    remainder maxCoefficient productWideB = - ((2 : ℚ) ^ (255 : Nat) - 2) ∧
    FitsCoefficient (floorQuotient (exactValue maxCoefficient) (exactValue productWideB) : ℚ) ∧
    ¬ FitsCoefficient (quotientProduct (exactValue maxCoefficient) (exactValue productWideB)) ∧
    AllowedResult maxCoefficient productWideB (.Ok (decimal (2 ^ 255 - 2) 0 true)) ∧
    ¬ AllowedResult maxCoefficient productWideB (.Err .CoefficientOverflow) := by
  have p : quotientProduct (exactValue maxCoefficient) (exactValue productWideB) =
      decimalValue (3 * (2 ^ 255 - 1)) 0 := by decide +kernel
  have w : ¬ FitsCoefficient (quotientProduct (exactValue maxCoefficient) (exactValue productWideB)) := by
    rw [p]
    exact tooWide (by decide) (by decide)
  exact ⟨by decide +kernel, ⟨-3, 0, by decide, by decide +kernel⟩, w,
    by unfold AllowedResult; decide +kernel, fun err => err.2 ⟨-(2 ^ 255 - 2), 0, by decide, by decide +kernel⟩⟩

private def finiteQuotientWideB := decimal (2 ^ 200) 0 false

theorem wideFiniteQuotientCoefficient :
    FitsCoefficient (floorQuotient (exactValue one) (exactValue finiteQuotientWideB) : ℚ) ∧
    FitsCoefficient (quotientProduct (exactValue one) (exactValue finiteQuotientWideB)) ∧
    (exactValue one / exactValue finiteQuotientWideB = decimalValue (5 ^ 200) (-200)) ∧
    ¬ FitsCoefficient (exactValue one / exactValue finiteQuotientWideB) ∧
    AllowedResult one finiteQuotientWideB (.Ok one) ∧
    ¬ AllowedResult one finiteQuotientWideB (.Err .CoefficientOverflow) := by
  have quotient : exactValue one / exactValue finiteQuotientWideB =
      decimalValue (5 ^ 200) (-200) := by decide +kernel
  have wide : ¬ FitsCoefficient (exactValue one / exactValue finiteQuotientWideB) := by
    rw [quotient]
    exact tooWide (by decide) (by decide)
  exact ⟨⟨0, 0, by decide, by decide +kernel⟩, ⟨0, 0, by decide, by decide +kernel⟩,
    quotient, wide, by unfold AllowedResult; decide +kernel,
    fun err => err.2 ⟨1, 0, by decide, by decide +kernel⟩⟩

theorem allowedAtFiniteWideQuotient (result : ModuloResult) :
    AllowedResult one finiteQuotientWideB result ↔
      ∃ stored, result = .Ok stored ∧ exactValue stored = 1 := by
  have nonzero : exactValue finiteQuotientWideB ≠ 0 := by decide +kernel
  have value : remainder one finiteQuotientWideB = 1 := by decide +kernel
  have fits : FitsCoefficient (remainder one finiteQuotientWideB) := by
    rw [value]
    exact ⟨1, 0, by decide, by decide +kernel⟩
  cases result with
  | Ok stored =>
    change (exactValue finiteQuotientWideB ≠ 0 ∧
      exactValue stored = remainder one finiteQuotientWideB) ↔ _
    simp [nonzero, value]
  | Err error =>
    cases error with
    | DivisionByZero => simp [AllowedResult, nonzero]
    | CoefficientOverflow =>
      unfold remainder at fits
      simp [AllowedResult, fits]

private theorem overflowForbidden (a b : FixedExactDecimal)
    (hr : FitsCoefficient (remainder a b)) :
    ¬ AllowedResult a b (.Err .CoefficientOverflow) :=
  fun h => h.2 hr

private def DmnResult (a b stored : FixedExactDecimal) : Prop :=
  AllowedResult a b (.Ok stored) ∧
  ¬ AllowedResult a b (.Err .CoefficientOverflow) ∧
  ¬ AllowedResult a b (.Err .DivisionByZero)

private theorem dmnResult {a b stored : FixedExactDecimal}
    (ok : AllowedResult a b (.Ok stored)) :
    DmnResult a b stored := by
  have hr := storedFits stored
  rw [ok.2] at hr
  exact ⟨ok, overflowForbidden a b hr, ok.1⟩

theorem dmnTable77IntegersAllowed :
    DmnResult twelve five (decimal 2 0 false) ∧
    DmnResult minusTwelve five (decimal 3 0 false) ∧
    DmnResult twelve minusFive (decimal 3 0 true) ∧
    DmnResult minusTwelve minusFive (decimal 2 0 true) := by
  refine ⟨dmnResult ?_, dmnResult ?_, dmnResult ?_, dmnResult ?_⟩ <;>
    (unfold AllowedResult; decide +kernel)

theorem dmnTable77DecimalsAllowed :
    DmnResult (decimal 101 (-1) false) (decimal 45 (-1) false) (decimal 11 (-1) false) ∧
    DmnResult (decimal 101 (-1) true) (decimal 45 (-1) false) (decimal 34 (-1) false) ∧
    DmnResult (decimal 101 (-1) false) (decimal 45 (-1) true) (decimal 34 (-1) true) ∧
    DmnResult (decimal 101 (-1) true) (decimal 45 (-1) true) (decimal 11 (-1) true) := by
  refine ⟨dmnResult ?_, dmnResult ?_, dmnResult ?_, dmnResult ?_⟩ <;>
    (unfold AllowedResult; decide +kernel)

theorem alignmentOnlyIsNotOverflow :
    remainder (decimal 1 80 false) one = 0 ∧
    AllowedResult (decimal 1 80 false) one (.Ok zero) ∧
    ¬ AllowedResult (decimal 1 80 false) one (.Err .CoefficientOverflow) := by
  refine ⟨by decide +kernel, by unfold AllowedResult; decide +kernel, ?_⟩
  exact overflowForbidden _ _ ⟨0, 0, by decide, by decide +kernel⟩

theorem unrepresentableRemainder :
    AllowedResult (decimal 1 (-80) true) one (.Err .CoefficientOverflow) ∧
    (∀ stored, ¬ AllowedResult (decimal 1 (-80) true) one (.Ok stored)) := by
  have r : remainder (decimal 1 (-80) true) one =
      decimalValue (10 ^ 80 - 1) (-80) := by decide +kernel
  have wide : ¬ FitsCoefficient (remainder (decimal 1 (-80) true) one) := by
    rw [r]
    exact tooWide (by decide) (by decide)
  refine ⟨⟨by decide +kernel, wide⟩, ?_⟩
  intro stored allowed
  have equal : exactValue stored = remainder (decimal 1 (-80) true) one := allowed.2
  rw [← equal] at wide
  exact wide (storedFits stored)

private theorem reportedResultAllowed {kernel : Kernel} (target : Target kernel)
    {a b : FixedExactDecimal} {out : RawModuloResult} (h : kernel a b = .ok out) :
    AllowedResult a b (resultView out) := by
  obtain ⟨r, hr, allowed⟩ := target a b
  have eq := Result.ok_injective (hr.symm.trans h)
  exact eq ▸ allowed

theorem rejectsUnchangedDividend (kernel : Kernel)
    (h : kernel twelve five = .ok (.Ok (.Wide twelve))) : ¬ Target kernel := by
  intro target
  have allowed := reportedResultAllowed target h
  exact (show ¬ exactValue twelve = remainder twelve five by decide +kernel) allowed.2

theorem rejectsDividendSign (kernel : Kernel) (stored : FixedExactDecimal)
    (value : exactValue stored = -2)
    (h : kernel minusTwelve five = .ok (.Ok (.Wide stored))) : ¬ Target kernel := by
  intro target
  have rightValue := (reportedResultAllowed target h).2
  change exactValue stored = remainder minusTwelve five at rightValue
  rw [value] at rightValue
  exact (show (-2 : ℚ) ≠ remainder minusTwelve five by decide +kernel) rightValue

theorem rejectsOverflowOnExponentMismatch (kernel : Kernel)
    (h : ∀ a b, a.exponent ≠ b.exponent → kernel a b = .ok (.Err .CoefficientOverflow)) :
    ¬ Target kernel := by
  intro target
  have output := h twelve (decimal 5 (-1) false) (by decide +kernel)
  exact overflowForbidden _ _ ⟨0, 0, by decide, by decide +kernel⟩ (reportedResultAllowed target output)

theorem rejectsMissingDivisionByZero (kernel : Kernel)
    (h : ∀ a b, kernel a b ≠ .ok (.Err .DivisionByZero)) : ¬ Target kernel := by
  intro target
  obtain ⟨result, eq, allowed⟩ := target twelve zero
  cases result with
  | Ok stored => exact allowed.1 (by decide +kernel)
  | Err error =>
    cases error with
    | DivisionByZero => exact h _ _ eq
    | CoefficientOverflow => exact allowed.1 (by decide +kernel)

theorem rejectsConstantZero : ¬ Target (fun _ _ => .ok (.Ok (.Wide zero))) := by
  intro target
  have allowed : AllowedResult twelve five (.Ok zero) := reportedResultAllowed target rfl
  exact (show exactValue zero ≠ remainder twelve five by decide +kernel) allowed.2

theorem rejectsAlwaysOverflow : ¬ Target (fun _ _ => .ok (.Err .CoefficientOverflow)) := by
  intro target
  have allowed : AllowedResult twelve five (.Err .CoefficientOverflow) :=
    reportedResultAllowed target rfl
  exact dmnTable77IntegersAllowed.1.2.1 allowed

#print axioms dmnTable77Integers
#print axioms dmnTable77Decimals
#print axioms equivalentStoredRemainders
#print axioms nonzeroRemainderSign
#print axioms zeroDividend
#print axioms zeroDivisor
#print axioms equalValues
#print axioms smallerMagnitudeAllSigns
#print axioms farApart
#print axioms maximumCoefficient
#print axioms i64ExtremesSmallDividend
#print axioms i64ExtremesLargeDividend
#print axioms wideQuotientCoefficient
#print axioms wideProductCoefficient
#print axioms wideFiniteQuotientCoefficient
#print axioms allowedAtFiniteWideQuotient
#print axioms overflowForbidden
#print axioms dmnResult
#print axioms dmnTable77IntegersAllowed
#print axioms dmnTable77DecimalsAllowed
#print axioms alignmentOnlyIsNotOverflow
#print axioms unrepresentableRemainder
#print axioms rejectsUnchangedDividend
#print axioms rejectsDividendSign
#print axioms rejectsOverflowOnExponentMismatch
#print axioms rejectsMissingDivisionByZero
#print axioms rejectsConstantZero
#print axioms rejectsAlwaysOverflow

end Feelite.DecimalModuloChecks
