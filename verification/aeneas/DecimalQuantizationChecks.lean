import DecimalQuantizationSpec

namespace Feelite.DecimalQuantizationChecks

open Aeneas.Std
open Feelite.DecimalQuantizationSpec
open feelite_decnum (Uint256)
open feelite_decnum.fixed_exact.normalized (ExactDecimal FixedExactDecimal)
open feelite_decnum.quantize (RoundingMode)

theorem table77Decimal :
    exactValue (roundedUnits .HalfEven false 100 3 (by decide)) (-2) false = 33 / 100 ∧
    requiredResult 3333333333333333333333333333333333 (-34) (-2) .HalfEven false = 33 / 100 ∧
    requiredResult 15 (-1) 0 .HalfEven false = 2 ∧
    requiredResult 25 (-1) 0 .HalfEven false = 2 := by
  decide +kernel

theorem table77Floor :
    requiredResult 15 (-1) 0 .Floor false = 1 ∧
    requiredResult 156 (-2) (-1) .Floor true = -16 / 10 := by
  decide +kernel

theorem table77Ceiling :
    requiredResult 15 (-1) 0 .Ceil false = 2 ∧
    requiredResult 156 (-2) (-1) .Ceil true = -15 / 10 := by
  decide +kernel

theorem table77RoundUp :
    requiredResult 55 (-1) 0 .AwayFromZero false = 6 ∧
    requiredResult 55 (-1) 0 .AwayFromZero true = -6 ∧
    requiredResult 1121 (-3) (-2) .AwayFromZero false = 113 / 100 ∧
    requiredResult 1126 (-3) (-2) .AwayFromZero true = -113 / 100 := by
  decide +kernel

theorem table77RoundDown :
    requiredResult 55 (-1) 0 .TowardZero false = 5 ∧
    requiredResult 55 (-1) 0 .TowardZero true = -5 ∧
    requiredResult 1121 (-3) (-2) .TowardZero false = 112 / 100 ∧
    requiredResult 1126 (-3) (-2) .TowardZero true = -112 / 100 := by
  decide +kernel

theorem table77RoundHalfUp :
    requiredResult 55 (-1) 0 .HalfUp false = 6 ∧
    requiredResult 55 (-1) 0 .HalfUp true = -6 ∧
    requiredResult 1121 (-3) (-2) .HalfUp false = 112 / 100 ∧
    requiredResult 1126 (-3) (-2) .HalfUp true = -113 / 100 := by
  decide +kernel

theorem table77RoundHalfDown :
    requiredResult 55 (-1) 0 .HalfDown false = 5 ∧
    requiredResult 55 (-1) 0 .HalfDown true = -5 ∧
    requiredResult 1121 (-3) (-2) .HalfDown false = 112 / 100 ∧
    requiredResult 1126 (-3) (-2) .HalfDown true = -113 / 100 := by
  decide +kernel

theorem halfModeTies :
    requiredResult 15 (-1) 0 .HalfEven false = 2 ∧
    requiredResult 15 (-1) 0 .HalfEven true = -2 ∧
    requiredResult 25 (-1) 0 .HalfEven false = 2 ∧
    requiredResult 25 (-1) 0 .HalfEven true = -2 ∧
    requiredResult 25 (-1) 0 .HalfUp false = 3 ∧
    requiredResult 25 (-1) 0 .HalfUp true = -3 ∧
    requiredResult 15 (-1) 0 .HalfDown false = 1 ∧
    requiredResult 15 (-1) 0 .HalfDown true = -1 := by
  decide +kernel

theorem gridValueAndFinerTarget :
    requiredResult 1200 (-2) 0 .Floor true = -12 ∧
    requiredResult 1200 (-2) 0 .AwayFromZero false = 12 ∧
    requiredResult 13 2 (-2) .HalfUp true = -1300 ∧
    requiredResult 1 0 (-38) .HalfEven false = 1 := by
  decide +kernel

theorem zeroAnyExponent (source target : Int) (mode : RoundingMode) (negative : Bool) :
    requiredResult 0 source target mode negative = 0 := rfl

theorem targetFarAboveSource :
    requiredResult 7 (-1000) 2 .HalfEven false = 0 ∧
    requiredResult 7 (-1000) 2 .HalfUp true = 0 ∧
    requiredResult 7 (-1000) 2 .HalfDown false = 0 ∧
    requiredResult 7 (-1000) 2 .TowardZero true = 0 ∧
    requiredResult 7 (-1000) 2 .AwayFromZero false = 100 ∧
    requiredResult 7 (-1000) 2 .Floor true = -100 ∧
    requiredResult 7 (-1000) 2 .Floor false = 0 ∧
    requiredResult 7 (-1000) 2 .Ceil true = 0 ∧
    requiredResult 7 (-1000) 2 .Ceil false = 100 := by
  decide +kernel

private def uint256 (coefficient : Nat) : Uint256 :=
  let word (shift : Nat) :=
    U64.ofNatCore (coefficient / 2 ^ shift % 2 ^ 64) (Nat.mod_lt _ (by decide))
  Array.from [word 0, word 64, word 128, word 192] rfl

private def i64 (exponent : Int)
    (fits : -(2 ^ 63 : Int) ≤ exponent ∧ exponent < (2 ^ 63 : Int) := by decide) : I64 :=
  I64.ofIntCore exponent fits

private def maxCoefficient := coefficientValue (uint256 (2 ^ 256 - 1))

theorem maxUint256 :
    maxCoefficient = 2 ^ 256 - 1 ∧
    requiredResult maxCoefficient 0 0 .HalfEven false =
      115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧
    requiredResult maxCoefficient 0 1 .TowardZero false =
      115792089237316195423570985008687907853269984665640564039457584007913129639930 ∧
    requiredResult maxCoefficient 0 1 .AwayFromZero false =
      115792089237316195423570985008687907853269984665640564039457584007913129639940 := by
  decide +kernel

theorem scaleEndpoints :
    InDomain (i64 (-6176)) ∧ InDomain (i64 6111) ∧
    ¬ InDomain (i64 (-6177)) ∧ ¬ InDomain (i64 6112) := by
  unfold InDomain
  decide +kernel

theorem minI64Source :
    requiredResult 1 (i64 (-(2 ^ 63))).val (i64 0).val .HalfEven false = 0 ∧
    requiredResult 1 (i64 (-(2 ^ 63))).val (i64 0).val .Floor true = -1 ∧
    requiredResult 1 (i64 (-(2 ^ 63))).val (i64 0).val .Ceil false = 1 ∧
    requiredResult 1 (i64 (-(2 ^ 63))).val (i64 (-6176)).val .HalfDown true = 0 := by
  decide +kernel

theorem minI64SourceAtMaxTarget :
    requiredResult 1 (i64 (-(2 ^ 63))).val (i64 6111).val .Ceil false =
      exactValue 1 6111 false := rfl

theorem maxI64Source :
    requiredResult 13 (i64 (2 ^ 63 - 1)).val (i64 (-6176)).val .Floor true =
      exactValue 13 (i64 (2 ^ 63 - 1)).val true := by
  have finer : (i64 (-6176)).val ≤ (i64 (2 ^ 63 - 1)).val := by decide +kernel
  simp only [requiredResult, ite_eq_right (by decide : (13 : Nat) ≠ 0), ite_eq_left finer]

private def fixed (coefficient : Nat) (exponent : I64) (negative : Bool) :
    FixedExactDecimal :=
  ⟨uint256 coefficient, exponent, negative⟩

theorem noncanonicalOutputHasRequiredValue :
    OutputHasRequiredValue (fixed 15 (i64 (-1)) false) (i64 0) .HalfEven
      (.Wide (fixed 20 (i64 (-1)) false)) := by
  unfold OutputHasRequiredValue
  decide +kernel

private def modeMapKernel (pick : RoundingMode → Bool → RoundingMode × Bool) : Kernel :=
  fun input target mode =>
    if target.val ≤ input.exponent.val then .ok (.Wide input)
    else
      let magnitude := coefficientValue input.coefficient
      let gap := min (target.val - input.exponent.val).toNat (Nat.log 10 magnitude + 2)
      let picked := pick mode input.negative
      let units := roundedUnits picked.1 picked.2 magnitude (10 ^ gap) (Nat.pow_pos (by decide))
      .ok (.Wide (fixed units target input.negative))

private def identityKernel : Kernel := fun input _ _ => .ok (.Wide input)

private def fixedModeKernel (fixedMode : RoundingMode) : Kernel :=
  modeMapKernel fun _ negative => (fixedMode, negative)

private theorem rejectsAt (kernel : Kernel) (input : FixedExactDecimal) (target : I64)
    (mode : RoundingMode) (stored : ExactDecimal) (domain : InDomain target)
    (returns : kernel input target mode = .ok stored)
    (wrong : ¬ OutputHasRequiredValue input target mode stored) :
    ¬ Target kernel := by
  intro holds
  obtain ⟨actual, returned, correct⟩ := holds input target mode domain
  rw [returns] at returned
  cases Result.ok_injective returned
  exact wrong correct

theorem rejectsIdentity : ¬ Target identityKernel := by
  apply rejectsAt identityKernel (fixed 15 (i64 (-1)) false) (i64 0) .HalfEven
    (.Wide (fixed 15 (i64 (-1)) false))
  · unfold InDomain
    decide +kernel
  · rfl
  · unfold OutputHasRequiredValue
    decide +kernel

theorem rejectsAlwaysTruncating : ¬ Target (fixedModeKernel .TowardZero) := by
  apply rejectsAt (fixedModeKernel .TowardZero) (fixed 55 (i64 (-1)) true) (i64 0) .AwayFromZero
    (.Wide (fixed 5 (i64 0) true))
  · unfold InDomain
    decide +kernel
  · rfl
  · unfold OutputHasRequiredValue
    decide +kernel

theorem rejectsAlwaysHalfEven : ¬ Target (fixedModeKernel .HalfEven) := by
  apply rejectsAt (fixedModeKernel .HalfEven) (fixed 25 (i64 (-1)) false) (i64 0) .HalfUp
    (.Wide (fixed 2 (i64 0) false))
  · unfold InDomain
    decide +kernel
  · rfl
  · unfold OutputHasRequiredValue
    decide +kernel

theorem digitCountEqualsGap : requiredResult 5 (-1) 0 .HalfUp false = 1 := by decide +kernel

theorem tiesAtGapTwo :
    requiredResult 250 (-2) 0 .HalfDown false = 2 ∧
    requiredResult 251 (-2) 0 .HalfDown false = 3 := by decide +kernel

theorem sameValueDifferentStorage (mode : RoundingMode) (negative : Bool) :
    requiredResult 15 (-1) 0 mode negative = requiredResult 150 (-2) 0 mode negative := by
  cases mode <;> cases negative <;> decide +kernel

private def signIgnoringKernel : Kernel := modeMapKernel fun mode _ => (mode, false)

private def swapHalf : RoundingMode → RoundingMode
  | .HalfUp => .HalfDown
  | .HalfDown => .HalfUp
  | mode => mode

private def negativeHalfSwapKernel : Kernel :=
  modeMapKernel fun mode negative => (if negative then swapHalf mode else mode, negative)

theorem rejectsSignIgnoringFloor : ¬ Target signIgnoringKernel := by
  apply rejectsAt signIgnoringKernel (fixed 15 (i64 (-1)) true) (i64 0) .Floor
    (.Wide (fixed 1 (i64 0) true))
  · unfold InDomain
    decide +kernel
  · rfl
  · unfold OutputHasRequiredValue
    decide +kernel

theorem rejectsNegativeHalfSwap : ¬ Target negativeHalfSwapKernel := by
  apply rejectsAt negativeHalfSwapKernel (fixed 55 (i64 (-1)) true) (i64 0) .HalfUp
    (.Wide (fixed 5 (i64 0) true))
  · unfold InDomain
    decide +kernel
  · rfl
  · unfold OutputHasRequiredValue
    decide +kernel

#print axioms table77Decimal
#print axioms table77Floor
#print axioms table77Ceiling
#print axioms table77RoundUp
#print axioms table77RoundDown
#print axioms table77RoundHalfUp
#print axioms table77RoundHalfDown
#print axioms halfModeTies
#print axioms gridValueAndFinerTarget
#print axioms zeroAnyExponent
#print axioms targetFarAboveSource
#print axioms maxUint256
#print axioms scaleEndpoints
#print axioms minI64Source
#print axioms minI64SourceAtMaxTarget
#print axioms maxI64Source
#print axioms noncanonicalOutputHasRequiredValue
#print axioms rejectsIdentity
#print axioms rejectsAlwaysTruncating
#print axioms rejectsAlwaysHalfEven
#print axioms digitCountEqualsGap
#print axioms tiesAtGapTwo
#print axioms sameValueDifferentStorage
#print axioms rejectsSignIgnoringFloor
#print axioms rejectsNegativeHalfSwap

end Feelite.DecimalQuantizationChecks
