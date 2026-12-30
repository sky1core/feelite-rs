import DivisionFinalStatementTypes
import DivisionQuantum

namespace Feelite.DivisionChecks

open Aeneas.Std
open Feelite.DivisionSpec
open Feelite.DivisionProof (divisionWithRoundingRange checkedQuotient outsideRoundingRange exceedsTicks)
open Feelite.DivisionCorePremises (encode256 coefficientValue_lt InNormalizeDomain NormalizeFn
  NormalizePremise NormalizeResult normalizeInputValue)
open feelite_decnum.fixed_exact.normalized (ExactDecimal)
open feelite_decnum.fixed_division (CompactDivisionKind CompactDivisionError)

private def decimal (c : Nat) (e : I64 := 0#i64) (negative : Bool := false) :
    FixedExactDecimal := ⟨encode256 c, e, negative⟩

private def zero := decimal 0
private def one := decimal 1
private def two := decimal 2
private def three := decimal 3
private def six := decimal 6
private def s0 : CompactDivisionKind := .HalfEven 0#u8
private def s2 : CompactDivisionKind := .HalfEven 2#u8
private def s19 : CompactDivisionKind := .HalfEven 19#u8
private def s38 : CompactDivisionKind := .HalfEven 38#u8
private def kinds : List CompactDivisionKind := [.Exact, .Floor, .Ceil, s0, s2, s19, s38]

local instance (q : ℚ) : Decidable (FiniteDecimal q) := by
  unfold FiniteDecimal
  infer_instance

local instance (kind : CompactDivisionKind) (q : ℚ) :
    Decidable (HasRequiredFiniteQuotient kind q) := by
  cases kind <;> unfold HasRequiredFiniteQuotient <;> infer_instance

local instance (kind : CompactDivisionKind) : Decidable (InDomain kind) := by
  cases kind <;> unfold InDomain <;> infer_instance

local instance (a b kind stored) : Decidable (HasRequiredValue a b kind stored) := by
  unfold HasRequiredValue
  infer_instance

local instance (a b kind stored) : Decidable (AllowedResult a b kind (.Ok stored)) := by
  change Decidable (exactValue b ≠ 0 ∧ HasRequiredFiniteQuotient kind _ ∧
    HasRequiredValue a b kind stored)
  infer_instance

local instance (a b kind) : Decidable (AllowedError a b kind .NonTerminating) := by
  cases kind <;> unfold AllowedError <;> infer_instance

local instance (kind : CompactDivisionKind) (q : ℚ) : Decidable (outsideRoundingRange kind q) := by
  cases kind <;> simp only [outsideRoundingRange, exceedsTicks] <;> infer_instance

theorem storedFits (x : FixedExactDecimal) : FitsStorage (exactValue x) := by
  refine ⟨if x.negative then -(coefficientValue x.coefficient : Int)
      else (coefficientValue x.coefficient : Int), x.exponent.val, ?_, x.exponent.hBounds, rfl⟩
  have fits := coefficientValue_lt x.coefficient
  cases x.negative <;> simpa [Feelite.DivisionCorePremises.capacity] using fits

private theorem successRulesOutErrors {a b kind stored}
    (h : AllowedResult a b kind (.Ok stored)) (error : CompactDivisionError) :
    ¬ AllowedResult a b kind (.Err error) := by
  obtain ⟨nonzero, finite, value⟩ := h
  cases error with
  | ZeroDivisor => exact nonzero
  | NonTerminating =>
    intro e
    cases kind
    · exact e.2 finite
    · exact e.2
    · exact e.2
    · exact e.2
  | Unrepresentable =>
    exact fun e => e.2.2 (value ▸ storedFits stored)

private theorem mustSucceedAt (a b kind) (result : DivisionResult)
    (fits : ∃ stored, AllowedResult a b kind (.Ok stored))
    (allowed : AllowedResult a b kind result) :
    ∃ stored, result = .Ok stored ∧ HasRequiredValue a b kind stored := by
  cases result with
  | Ok stored => exact ⟨stored, rfl, allowed.2.2⟩
  | Err error =>
    obtain ⟨stored, success⟩ := fits
    exact (successRulesOutErrors success error allowed).elim

theorem exactQuotients :
    AllowedResult six two .Exact (.Ok three) ∧
    AllowedResult one (decimal 8) .Exact (.Ok (decimal 125 (-3)#i64)) ∧
    AllowedResult six two .Exact (.Ok (decimal 30 (-1)#i64)) ∧
    AllowedResult (decimal 60 (-1)#i64) two .Exact (.Ok three) := by
  decide +kernel

theorem repeatingQuotientsExact :
    AllowedError one three .Exact .NonTerminating ∧
    AllowedError two three .Exact .NonTerminating := by
  decide +kernel

theorem repeatingQuotientsFloorAndCeil :
    AllowedResult one three .Floor (.Ok zero) ∧
    AllowedResult two three .Floor (.Ok zero) ∧
    AllowedResult one three .Ceil (.Ok one) ∧
    AllowedResult two three .Ceil (.Ok one) := by
  decide +kernel

theorem repeatingQuotientsHalfEven :
    AllowedResult one three s0 (.Ok zero) ∧ AllowedResult two three s0 (.Ok one) ∧
    AllowedResult one three s2 (.Ok (decimal 33 (-2)#i64)) ∧
    AllowedResult two three s2 (.Ok (decimal 67 (-2)#i64)) ∧
    AllowedResult one three s19 (.Ok (decimal 3333333333333333333 (-19)#i64)) ∧
    AllowedResult two three s19 (.Ok (decimal 6666666666666666667 (-19)#i64)) ∧
    AllowedResult one three s38 (.Ok (decimal 33333333333333333333333333333333333333 (-38)#i64)) ∧
    AllowedResult two three s38 (.Ok (decimal 66666666666666666666666666666666666667 (-38)#i64)) := by
  decide +kernel

theorem nearestTiesAndSigns :
    AllowedResult (decimal 5) two s0 (.Ok two) ∧
    AllowedResult three two s0 (.Ok two) ∧
    AllowedResult (decimal 5 0#i64 true) two s0 (.Ok (decimal 2 0#i64 true)) ∧
    AllowedResult three (decimal 2 0#i64 true) s0 (.Ok (decimal 2 0#i64 true)) ∧
    AllowedResult (decimal 3 0#i64 true) (decimal 2 0#i64 true) s0 (.Ok two) ∧
    AllowedResult one two s0 (.Ok zero) ∧
    AllowedResult (decimal 1999 (-3)#i64) two s2 (.Ok one) := by
  decide +kernel

theorem signsAllKinds :
    let negativeThree := decimal 3 0#i64 true
    let negativeTwo := decimal 2 0#i64 true
    let negativeOne := decimal 1 0#i64 true
    let positiveFraction := decimal 15 (-1)#i64
    let negativeFraction := decimal 15 (-1)#i64 true
    AllowedResult three two .Exact (.Ok positiveFraction) ∧
    AllowedResult negativeThree two .Exact (.Ok negativeFraction) ∧
    AllowedResult three negativeTwo .Exact (.Ok negativeFraction) ∧
    AllowedResult negativeThree negativeTwo .Exact (.Ok positiveFraction) ∧
    AllowedResult three two .Floor (.Ok one) ∧
    AllowedResult negativeThree two .Floor (.Ok negativeTwo) ∧
    AllowedResult three negativeTwo .Floor (.Ok negativeTwo) ∧
    AllowedResult negativeThree negativeTwo .Floor (.Ok one) ∧
    AllowedResult three two .Ceil (.Ok two) ∧
    AllowedResult negativeThree two .Ceil (.Ok negativeOne) ∧
    AllowedResult three negativeTwo .Ceil (.Ok negativeOne) ∧
    AllowedResult negativeThree negativeTwo .Ceil (.Ok two) ∧
    AllowedResult (decimal 2 0#i64 true) three s2 (.Ok (decimal 67 (-2)#i64 true)) ∧
    AllowedResult two negativeThree s2 (.Ok (decimal 67 (-2)#i64 true)) ∧
    AllowedResult (decimal 2 0#i64 true) negativeThree s2 (.Ok (decimal 67 (-2)#i64)) := by
  dsimp only
  decide +kernel

private def minExponent : I64 := (-9223372036854775808)#i64
private def maxExponent : I64 := 9223372036854775807#i64

theorem zeroDividend :
    ∀ kind ∈ kinds, AllowedResult (decimal 0 minExponent true) (decimal 3 0#i64 true) kind
      (.Ok (decimal 0 maxExponent true)) := by
  intro kind member
  simp only [kinds, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem zeroDivisor :
    ∀ kind ∈ kinds, AllowedError zero (decimal 0 maxExponent true) kind .ZeroDivisor := by
  intro kind _
  change exactValue (decimal 0 maxExponent true) = 0
  decide +kernel

theorem publicationAndQuantumBoundaries :
    let m := decimal 1 (-38)#i64
    AllowedResult m two .Exact (.Ok (decimal 5 (-39)#i64)) ∧
    AllowedResult m two s38 (.Ok zero) ∧
    AllowedResult (decimal 3 (-38)#i64) (decimal 8) s38 (.Ok zero) ∧
    AllowedResult (decimal 5 (-38)#i64) (decimal 8) s38 (.Ok m) ∧
    AllowedResult (decimal 3 (-38)#i64) two s38 (.Ok (decimal 2 (-38)#i64)) ∧
    AllowedResult (decimal (2 * (10 ^ 38 - 1))) two .Exact (.Ok (decimal (10 ^ 38 - 1))) := by
  dsimp only
  decide +kernel

private def maximumCoefficient := decimal (2 ^ 256 - 1)

theorem coefficientBoundary :
    coefficientValue maximumCoefficient.coefficient = 2 ^ 256 - 1 ∧
    AllowedResult maximumCoefficient one .Exact (.Ok maximumCoefficient) ∧
    AllowedResult maximumCoefficient one s38 (.Ok maximumCoefficient) ∧
    AllowedResult maximumCoefficient (decimal 1 (-1)#i64) .Floor
      (.Ok (decimal (2 ^ 256 - 1) 1#i64)) := by
  decide +kernel

theorem scaleDomain :
    InDomain s0 ∧ InDomain s38 ∧ ¬ InDomain (.HalfEven 39#u8) ∧
    ¬ InDomain (.HalfEven 255#u8) := by
  decide +kernel

private theorem oneAt (exponent : I64) :
    exactValue (decimal 1 exponent) = (10 : ℚ) ^ exponent.val := by
  change decimalValue 1 exponent.val = _
  simp [decimalValue]

private theorem oneAtNonzero (e : I64) : exactValue (decimal 1 e) ≠ 0 := by
  rw [oneAt]
  exact zpow_ne_zero _ (by decide)

private theorem oneAtQuotient (a b : I64) :
    exactValue (decimal 1 a) / exactValue (decimal 1 b) = (10 : ℚ) ^ (a.val - b.val) := by
  rw [oneAt, oneAt, zpow_sub₀ (by decide : (10 : ℚ) ≠ 0)]

private theorem sameExponent (e : I64) :
    AllowedResult (decimal 1 e) (decimal 1 e) .Exact (.Ok one) := by
  refine ⟨oneAtNonzero e, ?_, ?_⟩
  · change FiniteDecimal (_ / _)
    rw [div_self (oneAtNonzero e)]
    decide +kernel
  · change exactValue one = _ / _
    rw [div_self (oneAtNonzero e)]
    decide +kernel

theorem i64EqualExtremes :
    AllowedResult (decimal 1 minExponent) (decimal 1 minExponent) .Exact (.Ok one) ∧
    AllowedResult (decimal 1 maxExponent) (decimal 1 maxExponent) .Exact (.Ok one) :=
  ⟨sameExponent minExponent, sameExponent maxExponent⟩

private theorem nonnegativePowerFinite (e : Int) (nonnegative : 0 ≤ e) :
    FiniteDecimal ((10 : ℚ) ^ e) := by
  have power : (10 : ℚ) ^ e = ((10 ^ e.toNat : Nat) : ℚ) := by
    conv_lhs => rw [← Int.toNat_of_nonneg nonnegative, zpow_natCast]
    rw [Nat.cast_pow]
    norm_num
  unfold FiniteDecimal
  rw [power, Rat.den_natCast]
  exact one_dvd _

private theorem tenAt (e : I64) :
    exactValue (decimal 10 e) = (10 : ℚ) * (10 : ℚ) ^ e.val := by
  change decimalValue 10 e.val = _
  simp [decimalValue]

private theorem powerAsDecimal (e : Int) : (10 : ℚ) ^ e = decimalValue 1 e := by
  simp [decimalValue]

theorem i64RetainedTrailingZero :
    AllowedResult (decimal 1 maxExponent) (decimal 1 (-1)#i64) .Exact
      (.Ok (decimal 10 maxExponent)) ∧
    ¬ AllowedError (decimal 1 maxExponent) (decimal 1 (-1)#i64) .Exact .Unrepresentable := by
  have allowed : AllowedResult (decimal 1 maxExponent) (decimal 1 (-1)#i64) .Exact
      (.Ok (decimal 10 maxExponent)) := by
    refine ⟨oneAtNonzero _, ?_, ?_⟩
    · change FiniteDecimal (_ / _)
      rw [oneAtQuotient]
      exact nonnegativePowerFinite _ (by decide +kernel)
    · change exactValue (decimal 10 maxExponent) = exactValue (decimal 1 maxExponent) /
        exactValue (decimal 1 (-1)#i64)
      rw [tenAt, oneAtQuotient, show maxExponent.val - ((-1)#i64 : I64).val =
        maxExponent.val + 1 by decide +kernel]
      rw [zpow_add₀ (by decide : (10 : ℚ) ≠ 0), zpow_one, mul_comm]
  exact ⟨allowed, successRulesOutErrors allowed .Unrepresentable⟩

private theorem coefficientOfLowerExponent {c d e f : Int}
    (h : e ≤ f) (equal : decimalValue c e = decimalValue d f) :
    c = d * 10 ^ (f - e).toNat := by
  have gap : ((f - e).toNat : Int) = f - e := Int.toNat_of_nonneg (by omega)
  have ten : (10 : ℚ) ≠ 0 := by decide
  have shift : (10 : ℚ) ^ f = (10 : ℚ) ^ ((f - e).toNat : Int) * (10 : ℚ) ^ e := by
    rw [← zpow_add₀ ten, gap, show f - e + e = f by omega]
  have expand (c e : Int) : decimalValue c e = (c : ℚ) * (10 : ℚ) ^ e := by
    by_cases h : c = 0 <;> simp [decimalValue, h]
  rw [expand, expand, shift, ← mul_assoc, zpow_natCast] at equal
  have canceled := mul_right_cancel₀ (zpow_ne_zero e ten) equal
  exact_mod_cast canceled

private theorem unrepresentableCoefficient {c e : Int}
    (nonnegative : 0 ≤ c) (tooWide : 2 ^ 256 ≤ c.natAbs) (normalized : c % 10 ≠ 0) :
    ¬ FitsStorage (decimalValue c e) := by
  rintro ⟨d, f, width, _, equal⟩
  by_cases coarser : e < f
  · have shifted := coefficientOfLowerExponent (Int.le_of_lt coarser) equal.symm
    have gap : 0 < (f - e).toNat := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt gap)
    rw [hk, pow_succ, ← mul_assoc] at shifted
    exact normalized (Int.emod_eq_zero_of_dvd ⟨d * 10 ^ k, by rw [shifted, mul_comm]⟩)
  · have shifted := coefficientOfLowerExponent (Int.le_of_not_gt coarser) equal
    have positive : 0 < (10 : Int) ^ (e - f).toNat := pow_pos (by decide) _
    have grows := mul_le_mul_of_nonneg_left (show 1 ≤ (10 : Int) ^ (e - f).toNat by omega)
      nonnegative
    rw [mul_one, ← shifted] at grows
    omega

theorem coefficientOverflow :
    AllowedError one (decimal (2 ^ 111)) .Exact .Unrepresentable := by
  refine ⟨by decide +kernel, by
    change FiniteDecimal (exactValue one / exactValue (decimal (2 ^ 111)))
    decide +kernel, ?_⟩
  change ¬ FitsStorage (exactValue one / exactValue (decimal (2 ^ 111)))
  have value : exactValue one / exactValue (decimal (2 ^ 111)) =
      decimalValue (5 ^ 111) (-111) := by decide +kernel
  rw [value]
  exact unrepresentableCoefficient (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem noRoomAboveMaxExponent (f : Int) (tooHigh : maxExponent.val + 78 ≤ f) :
    ¬ FitsStorage (decimalValue 1 f) := by
  rintro ⟨c, e, hc, he, eq⟩
  have hmax : maxExponent.val = 2 ^ 63 - 1 := by decide +kernel
  have he' := he.2
  have gap : 78 ≤ (f - e).toNat := by omega
  have ceq := coefficientOfLowerExponent (show e ≤ f by omega) eq
  have powerBound : (10 : Nat) ^ 78 ≤ 10 ^ (f - e).toNat :=
    Nat.pow_le_pow_right (by decide) gap
  have powerTooWide : (2 : Nat) ^ 256 ≤ 10 ^ (f - e).toNat :=
    (by decide : (2 : Nat) ^ 256 ≤ 10 ^ 78).trans powerBound
  have absEq : c.natAbs = (10 : Nat) ^ (f - e).toNat := by
    rw [ceq, one_mul, Int.natAbs_pow]
    rfl
  omega

theorem i64OppositeExtremes :
    AllowedError (decimal 1 maxExponent) (decimal 1 minExponent) .Exact .Unrepresentable := by
  refine ⟨oneAtNonzero _, ?_, ?_⟩
  · change FiniteDecimal (_ / _)
    rw [oneAtQuotient]
    exact nonnegativePowerFinite _ (by decide +kernel)
  · change ¬ FitsStorage (exactValue (decimal 1 maxExponent) / exactValue (decimal 1 minExponent))
    rw [oneAtQuotient, powerAsDecimal]
    exact noRoomAboveMaxExponent _ (by decide +kernel)

private theorem allowedAt {kernel : Kernel} (target : divisionWithRoundingRange kernel)
    {a b : FixedExactDecimal} {kind : CompactDivisionKind} (domain : InDomain kind)
    (small : ¬ outsideRoundingRange kind (exactValue a / exactValue b))
    {result : RawDivisionResult} (hr : kernel a b kind = .ok result) :
    AllowedResult a b kind (resultView result) := by
  obtain ⟨r, eq, allowed⟩ := target a b kind domain
  cases Result.ok_injective (eq.symm.trans hr)
  exact allowed.2 small

theorem rejectsUnchangedDividend (kernel : Kernel) {result : RawDivisionResult}
    (h : kernel six two .Exact = .ok result) (view : resultView result = .Ok six) :
    ¬ divisionWithRoundingRange kernel := by
  intro target
  have allowed := allowedAt target (by trivial) (by simp [outsideRoundingRange]) h
  rw [view] at allowed
  exact (by decide +kernel : ¬ HasRequiredValue six two .Exact six) allowed.2.2

theorem rejectsTruncation (kernel : Kernel) (stored : ExactDecimal)
    (value : exactValue (toFixed stored) = 0)
    (h : kernel two three s0 = .ok (.Ok stored)) : ¬ divisionWithRoundingRange kernel := by
  intro target
  have wrong := (allowedAt target (by decide +kernel) (by decide +kernel) h).2.2
  unfold HasRequiredValue at wrong
  rw [value] at wrong
  exact (by decide +kernel : (0 : ℚ) ≠ requiredValue s0
    (exactValue two / exactValue three)) wrong

theorem rejectsAlwaysError (kernel : Kernel)
    (h : ∀ a b kind stored, kernel a b kind ≠ .ok (.Ok stored)) : ¬ divisionWithRoundingRange kernel := by
  intro target
  obtain ⟨result, eq, _, allowed⟩ := target six two .Exact trivial
  have allowed := allowed (by simp [outsideRoundingRange])
  cases result with
  | Ok stored => exact h _ _ _ stored eq
  | Err error =>
    exact successRulesOutErrors exactQuotients.1 error allowed

theorem rejectsMissingDivisionByZero (kernel : Kernel)
    (h : ∀ a b kind, kernel a b kind ≠ .ok (.Err .ZeroDivisor)) : ¬ divisionWithRoundingRange kernel := by
  intro target
  obtain ⟨result, eq, _, allowed⟩ := target zero (decimal 0 maxExponent true) .Exact trivial
  have allowed := allowed (by simp [outsideRoundingRange])
  cases result with
  | Ok _ => exact allowed.1 (by decide +kernel)
  | Err error =>
    cases error with
    | ZeroDivisor => exact h _ _ _ eq
    | NonTerminating | Unrepresentable =>
      exact allowed.1 (by decide +kernel)

theorem rejectsIgnoredSigns (kernel : Kernel)
    (h : kernel six two .Exact = kernel six (decimal 2 0#i64 true) .Exact) :
    ¬ divisionWithRoundingRange kernel := by
  intro target
  obtain ⟨result, eq, _, allowed⟩ := target six two .Exact trivial
  have allowed := allowed (by simp [outsideRoundingRange])
  cases result with
  | Err error => exact successRulesOutErrors exactQuotients.1 error allowed
  | Ok stored =>
    rw [h] at eq
    have pos := allowed.2.2
    have neg := (allowedAt target (by trivial) (by simp [outsideRoundingRange]) eq).2.2
    unfold HasRequiredValue at pos neg
    exact (by decide +kernel : requiredValue .Exact (exactValue six / exactValue two) ≠
      requiredValue .Exact (exactValue six / exactValue (decimal 2 0#i64 true))) (pos.symm.trans neg)

private def sixPointZero := decimal 60 (-1)#i64
private def threePointZero := decimal 30 (-1)#i64

theorem cohortRepresentationsIndividuallyAllowed :
    exactValue six = exactValue sixPointZero ∧
    AllowedResult six two .Exact (.Ok three) ∧
    AllowedResult sixPointZero two .Exact (.Ok threePointZero) := by
  decide +kernel

theorem rejectsPathDependentRepresentation (kernel : Kernel) {plainResult scaledResult : RawDivisionResult}
    (plain : kernel six two .Exact = .ok plainResult)
    (scaled : kernel sixPointZero two .Exact = .ok scaledResult)
    (plainView : resultView plainResult = .Ok three)
    (scaledView : resultView scaledResult = .Ok threePointZero) :
    ¬ CohortTarget kernel := by
  intro target
  obtain ⟨result, result', plainEq, scaledEq, equal⟩ :=
    target six sixPointZero two two .Exact trivial cohortRepresentationsIndividuallyAllowed.1 rfl
  cases Result.ok_injective (plainEq.symm.trans plain)
  cases Result.ok_injective (scaledEq.symm.trans scaled)
  have views := congrArg resultView equal
  rw [plainView, scaledView] at views
  have exponentEqual := congrArg (fun r : DivisionResult => match r with
    | .Ok stored => stored.exponent.val
    | .Err _ => 0) views
  exact (by decide +kernel : three.exponent.val ≠ threePointZero.exponent.val) exponentEqual

theorem rejectsPathDependentNormalization (normalize : NormalizeFn U64) {coarseResult fineResult : NormalizeResult}
    (coarse : normalize 3#u64 1#i128 false = .ok coarseResult)
    (fine : normalize 30#u64 0#i128 false = .ok fineResult)
    (coarseView : resultView coarseResult = .Ok (decimal 3 1#i64))
    (fineView : resultView fineResult = .Ok (decimal 30 0#i64)) :
    ¬ NormalizePremise (fun n => n.val) normalize := by
  intro premise
  have sameValue : normalizeInputValue (3#u64).val 1#i128 false =
      normalizeInputValue (30#u64).val 0#i128 false := by decide +kernel
  have equal := premise.result_eq_of_value_eq (by unfold InNormalizeDomain; decide)
    (by unfold InNormalizeDomain; decide) sameValue coarse fine
  have views := congrArg resultView equal
  rw [coarseView, fineView] at views
  have sameExponent := congrArg (fun r : core.result.Result FixedExactDecimal _ => match r with
    | .Ok stored => stored.exponent.val
    | .Err _ => 0) views
  exact (by decide : (decimal 3 1#i64).exponent.val ≠ (decimal 30 0#i64).exponent.val) sameExponent

private def halfEven19Coefficient (a b : FixedExactDecimal) : Int :=
  roundHalfEven ((exactValue a / exactValue b) * 10 ^ (19 : Nat))

theorem halfEven19NormalizesIntoWidth :
    let a := decimal (10 ^ 60)
    let b := decimal 21
    let a' := decimal (10 ^ 61)
    let b' := decimal 118
    let c := (halfEven19Coefficient a b).natAbs
    let c' := (halfEven19Coefficient a' b').natAbs
    (Feelite.DivisionCorePremises.bitWidth c = 259 ∧ c % 10 = 0 ∧
      Feelite.DivisionCorePremises.bitWidth (c / 10) = 255 ∧ (c / 10) % 10 ≠ 0 ∧
      AllowedResult a b s19 (.Ok (decimal (c / 10) (-18)#i64)) ∧
      outsideRoundingRange s19 (exactValue a / exactValue b)) ∧
    (Feelite.DivisionCorePremises.bitWidth c' = 259 ∧ c' % 10 = 0 ∧
      Feelite.DivisionCorePremises.bitWidth (c' / 10) = 256 ∧ (c' / 10) % 10 ≠ 0 ∧
      AllowedResult a' b' s19 (.Ok (decimal (c' / 10) (-18)#i64)) ∧
      outsideRoundingRange s19 (exactValue a' / exactValue b')) := by
  dsimp only
  decide +kernel

theorem halfEven19ExceedsWidthAfterNormalization :
    let a := decimal (10 ^ 60)
    let b := decimal 23
    let c := halfEven19Coefficient a b
    Feelite.DivisionCorePremises.bitWidth c.natAbs = 258 ∧ c % 10 ≠ 0 ∧
    AllowedError a b s19 .Unrepresentable := by
  dsimp only
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, trivial, ?_⟩
  have value : requiredValue s19 (exactValue (decimal (10 ^ 60)) / exactValue (decimal 23)) =
      decimalValue (halfEven19Coefficient (decimal (10 ^ 60)) (decimal 23)) (-19) := by
    decide +kernel
  change ¬ FitsStorage (requiredValue s19 _)
  rw [value]
  exact unrepresentableCoefficient (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem rejectsWidthCheckBeforeNormalization (kernel : Kernel)
    (rejects : ∀ a b, 2 ^ 256 ≤ (halfEven19Coefficient a b).natAbs →
      kernel a b s19 = .ok (.Err .Unrepresentable)) :
    ¬ divisionWithRoundingRange kernel := by
  intro target
  have earlyError := rejects maximumCoefficient one (by decide +kernel)
  have success : AllowedResult maximumCoefficient one s19 (.Ok maximumCoefficient) := by decide +kernel
  have small : ¬ outsideRoundingRange s19 (exactValue maximumCoefficient / exactValue one) := by decide +kernel
  exact successRulesOutErrors success .Unrepresentable (allowedAt target (by decide +kernel) small earlyError)

theorem halfEven19RangeRejectsChangedResults (kernel : Kernel) (target : divisionWithRoundingRange kernel) :
    kernel (decimal (10 ^ 60)) (decimal 21) s19 = .ok (.Err .Unrepresentable) ∧
    kernel (decimal (10 ^ 61)) (decimal 118) s19 = .ok (.Err .Unrepresentable) := by
  constructor
  · obtain ⟨r, run, big, _⟩ := target (decimal (10 ^ 60)) (decimal 21) s19 (by decide +kernel)
    have eq := big (by decide +kernel)
    cases r with
    | Ok _ => cases eq
    | Err err => cases eq; exact run
  · obtain ⟨r, run, big, _⟩ := target (decimal (10 ^ 61)) (decimal 118) s19 (by decide +kernel)
    have eq := big (by decide +kernel)
    cases r with
    | Ok _ => cases eq
    | Err err => cases eq; exact run

private def justBelowOne := decimal (10 ^ 39 - 1) (-39)#i64
private def justAboveOne := decimal (10 ^ 39 + 1) (-39)#i64

theorem directedRoundingAtOne :
    exactValue justBelowOne = 1 - (10 : ℚ) ^ (-39 : Int) ∧
    exactValue justAboveOne = 1 + (10 : ℚ) ^ (-39 : Int) ∧
    AllowedResult justBelowOne one .Floor (.Ok zero) ∧
    AllowedResult justAboveOne one .Ceil (.Ok two) ∧
    requiredValue .Floor (requiredValue s38 (exactValue justBelowOne / exactValue one)) = 1 ∧
    requiredValue .Ceil (requiredValue s38 (exactValue justAboveOne / exactValue one)) = 1 := by
  decide +kernel

theorem rejectsHalfEvenBeforeDirectedRounding (kernel : Kernel)
    (earlyRound :
      (∃ stored, kernel justBelowOne one .Floor = .ok (.Ok stored) ∧
        exactValue (toFixed stored) = requiredValue .Floor
          (requiredValue s38 (exactValue justBelowOne / exactValue one))) ∨
      (∃ stored, kernel justAboveOne one .Ceil = .ok (.Ok stored) ∧
        exactValue (toFixed stored) = requiredValue .Ceil
          (requiredValue s38 (exactValue justAboveOne / exactValue one)))) :
    ¬ divisionWithRoundingRange kernel := by
  intro target
  rcases earlyRound with ⟨stored, returns, value⟩ | ⟨stored, returns, value⟩
  · have correct := (allowedAt target (kind := .Floor) trivial (by decide +kernel) returns).2.2
    unfold HasRequiredValue at correct
    exact (by decide +kernel : requiredValue .Floor
      (requiredValue s38 (exactValue justBelowOne / exactValue one)) ≠
        requiredValue .Floor (exactValue justBelowOne / exactValue one)) (value.symm.trans correct)
  · have correct := (allowedAt target (kind := .Ceil) trivial (by decide +kernel) returns).2.2
    unfold HasRequiredValue at correct
    exact (by decide +kernel : requiredValue .Ceil
      (requiredValue s38 (exactValue justAboveOne / exactValue one)) ≠
        requiredValue .Ceil (exactValue justAboveOne / exactValue one)) (value.symm.trans correct)

private theorem negativePowerFinite (n : Nat) : FiniteDecimal ((10 : ℚ) ^ (-(n : Int))) := by
  unfold FiniteDecimal
  rw [zpow_neg, zpow_natCast, ← inv_pow, Rat.den_pow, show ((10 : ℚ)⁻¹).den = 10 by decide +kernel]
  exact Nat.pow_dvd_pow 10 ((Nat.le_log2 (pow_ne_zero _ (by decide))).2
    (Nat.pow_le_pow_left (by decide) _))

theorem i64LowerExponentBoundary :
    AllowedError (decimal 1 minExponent) (decimal 10) .Exact .Unrepresentable ∧
    AllowedResult (decimal 10 minExponent) (decimal 10) .Exact (.Ok (decimal 1 minExponent)) := by
  have ten : exactValue (decimal 10) = 10 := by decide +kernel
  have tenNonzero : (10 : ℚ) ≠ 0 := by decide
  have divisorNonzero : exactValue (decimal 10) ≠ 0 := by rwa [ten]
  have quotient : exactValue (decimal 1 minExponent) / exactValue (decimal 10) =
      (10 : ℚ) ^ (minExponent.val - 1) := by
    rw [show exactValue (decimal 10) = exactValue (decimal 1 1#i64) by decide +kernel, oneAtQuotient]
    rfl
  have retained : exactValue (decimal 10 minExponent) / exactValue (decimal 10) =
      (10 : ℚ) ^ minExponent.val := by
    rw [ten, tenAt, mul_comm, mul_div_cancel_right₀ _ tenNonzero]
  have low : minExponent.val = -(2 ^ 63 : Int) := by decide +kernel
  refine ⟨⟨divisorNonzero, ?_, ?_⟩, ⟨divisorNonzero, ?_, ?_⟩⟩
  · change FiniteDecimal (_ / _)
    rw [quotient, show minExponent.val - 1 = -((2 ^ 63 + 1 : Nat) : Int) by decide +kernel]
    exact negativePowerFinite _
  · change ¬ FitsStorage (_ / _)
    rw [quotient, powerAsDecimal]
    rintro ⟨c, e, _, ⟨elo, _⟩, equal⟩
    have coefficient := coefficientOfLowerExponent (show minExponent.val - 1 ≤ e by omega) equal.symm
    have gap : 0 < (e - (minExponent.val - 1)).toNat := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt gap)
    rw [hk, pow_succ, ← mul_assoc] at coefficient
    omega
  · change FiniteDecimal (_ / _)
    rw [retained, show minExponent.val = -((2 ^ 63 : Nat) : Int) by decide +kernel]
    exact negativePowerFinite _
  · exact (oneAt minExponent).trans retained.symm

#print axioms storedFits
#print axioms successRulesOutErrors
#print axioms mustSucceedAt
#print axioms exactQuotients
#print axioms repeatingQuotientsExact
#print axioms repeatingQuotientsFloorAndCeil
#print axioms repeatingQuotientsHalfEven
#print axioms nearestTiesAndSigns
#print axioms signsAllKinds
#print axioms zeroDividend
#print axioms zeroDivisor
#print axioms publicationAndQuantumBoundaries
#print axioms coefficientBoundary
#print axioms coefficientOverflow
#print axioms scaleDomain
#print axioms oneAt
#print axioms oneAtNonzero
#print axioms oneAtQuotient
#print axioms sameExponent
#print axioms i64EqualExtremes
#print axioms nonnegativePowerFinite
#print axioms tenAt
#print axioms powerAsDecimal
#print axioms i64RetainedTrailingZero
#print axioms coefficientOfLowerExponent
#print axioms unrepresentableCoefficient
#print axioms noRoomAboveMaxExponent
#print axioms i64OppositeExtremes
#print axioms allowedAt
#print axioms rejectsUnchangedDividend
#print axioms rejectsTruncation
#print axioms rejectsAlwaysError
#print axioms rejectsMissingDivisionByZero
#print axioms rejectsIgnoredSigns
#print axioms cohortRepresentationsIndividuallyAllowed
#print axioms rejectsPathDependentRepresentation
#print axioms rejectsPathDependentNormalization
#print axioms halfEven19NormalizesIntoWidth
#print axioms halfEven19ExceedsWidthAfterNormalization
#print axioms rejectsWidthCheckBeforeNormalization
#print axioms halfEven19RangeRejectsChangedResults
#print axioms directedRoundingAtOne
#print axioms rejectsHalfEvenBeforeDirectedRounding
#print axioms negativePowerFinite
#print axioms i64LowerExponentBoundary

end Feelite.DivisionChecks
