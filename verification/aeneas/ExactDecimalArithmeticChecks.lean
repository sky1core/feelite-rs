import ExactDecimalArithmeticSpec

namespace Feelite.ExactDecimalArithmeticChecks

open Aeneas.Std
open Feelite.ExactDecimalArithmeticSpec
open feelite_decnum.fixed_exact.normalized (FixedExactDecimal)

private def capacity : Nat := 2 ^ 256

private def decimal (coefficient : Nat) (exponent : Int := 0) (negative : Bool := false)
    (_coefficientFits : coefficient < capacity := by decide)
    (exponentFits : -(2 ^ 63 : Int) ≤ exponent ∧ exponent < (2 ^ 63 : Int) := by decide) :
    FixedExactDecimal :=
  let word (shift : Nat) :=
    U64.ofNatCore (coefficient / 2 ^ shift % 2 ^ 64) (Nat.mod_lt _ (by decide))
  ⟨Array.from [word 0, word 64, word 128, word 192] rfl,
    I64.ofIntCore exponent exponentFits, negative⟩

private def zero := decimal 0
private def tenth := decimal 1 (-1)
private def fifth := decimal 20 (-2)
private def maxCoefficient := decimal (capacity - 1)

theorem negativeZero :
    let signedZero := decimal 0 (-9) true
    exactValue signedZero = 0 ∧
    AllowedResult (requiredValue .Add signedZero tenth) (.Ok tenth) ∧
    AllowedResult (requiredValue .Multiply fifth signedZero) (.Ok zero) := by
  unfold AllowedResult
  decide +kernel

theorem equivalentOperands :
    requiredValue .Subtract tenth (decimal 10 (-2)) = 0 ∧
    requiredValue .Add tenth fifth = 3 / 10 ∧
    requiredValue .Add (decimal 10 (-2)) fifth = 3 / 10 := by
  decide +kernel

theorem subtractionDirection :
    requiredValue .Subtract tenth fifth = -(1 / 10) ∧
    requiredValue .Subtract fifth tenth = 1 / 10 := by
  decide +kernel

theorem signedFractionProduct :
    requiredValue .Multiply (decimal 1 (-1) true) fifth = -(1 / 50) := by
  decide +kernel

private theorem reportedResultAllowed {kernel : Kernel} (target : Target kernel)
    {op a b result} (returned : kernel op a b = .ok result) :
    AllowedResult (requiredValue op a b) result := by
  obtain ⟨out, equation, allowed⟩ := target op a b
  exact Result.ok_injective (equation.symm.trans returned) ▸ allowed

private theorem sumFits : FitsStorage (requiredValue .Add tenth fifth) :=
  ⟨3, -1, by decide, by decide, by decide, by decide +kernel⟩

theorem rejectsConstantZero : ¬ Target (fun _ _ _ => .ok (.Ok zero)) := by
  intro target
  have allowed : AllowedResult (requiredValue .Add tenth fifth) (.Ok zero) :=
    reportedResultAllowed target rfl
  exact (by decide +kernel : exactValue zero ≠ requiredValue .Add tenth fifth) allowed

theorem rejectsAlwaysUnrepresentable :
    ¬ Target (fun _ _ _ => .ok (.Err .Unrepresentable)) := by
  intro target
  have allowed : AllowedResult (requiredValue .Add tenth fifth) (.Err .Unrepresentable) :=
    reportedResultAllowed target rfl
  exact allowed sumFits

theorem rejectsAdditionOnly (kernel : Kernel) :
    ¬ Target (fun _ a b => kernel .Add a b) := by
  intro target
  obtain ⟨result, returned, sum⟩ := target .Add tenth fifth
  have difference : AllowedResult (requiredValue .Subtract tenth fifth) result :=
    reportedResultAllowed target returned
  cases result with
  | Ok stored =>
    change exactValue stored = requiredValue .Add tenth fifth at sum
    exact (by decide +kernel :
      requiredValue .Add tenth fifth ≠ requiredValue .Subtract tenth fifth)
        (sum.symm.trans difference)
  | Err error =>
    cases error
    exact sum sumFits

private def normalizedSum : Nat := (capacity + 4) / 10

theorem wideSumFitsAfterNormalization :
    let sum := requiredValue .Add maxCoefficient (decimal 5)
    capacity ≤ capacity - 1 + 5 ∧
    sum = (capacity : ℚ) + 4 ∧
    AllowedResult sum (.Ok (decimal normalizedSum 1)) ∧
    FitsStorage sum := by
  refine ⟨by decide +kernel, by decide +kernel, ?_,
    ⟨normalizedSum, 1, by decide, by decide, by decide, ?_⟩⟩
  · unfold AllowedResult
    decide +kernel
  · decide +kernel

theorem wideProductFitsAfterNormalization :
    let product := requiredValue .Multiply (decimal (2 ^ 200)) (decimal (5 ^ 40))
    capacity ≤ 2 ^ 200 * 5 ^ 40 ∧
    product = (2 : ℚ) ^ (200 : Nat) * 5 ^ (40 : Nat) ∧
    AllowedResult product (.Ok (decimal (2 ^ 160) 40)) ∧
    FitsStorage product := by
  refine ⟨by decide +kernel, by decide +kernel, ?_,
    ⟨2 ^ 160, 40, by decide, by decide, by decide, ?_⟩⟩
  · unfold AllowedResult
    decide +kernel
  · decide +kernel

private theorem capacityDoesNotFit : ¬ FitsStorage (capacity : ℚ) := by
  rintro ⟨c, e, hc, _, _, value⟩
  unfold decimalValue at value
  by_cases positive : 0 < e
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt positive)
    cases n with
    | zero => omega
    | succ n =>
      have widened : c * (10 : Int) ^ n * 10 = (capacity : Int) := by
        rw [zpow_natCast, pow_succ, ← mul_assoc] at value
        exact_mod_cast value
      have divisible : (10 : Int) ∣ (capacity : Int) :=
        ⟨c * 10 ^ n, by rw [← widened, mul_comm]⟩
      exact (by decide +kernel : ¬ (10 : Int) ∣ (capacity : Int)) divisible
  · have coefficientBound : (c : ℚ) ≤ (c.natAbs : ℚ) := by
      rw [← Int.cast_natCast]
      exact Int.cast_le.mpr Int.le_natAbs
    have powerBound : (10 : ℚ) ^ e ≤ 1 :=
      zpow_le_one_of_nonpos₀ (by decide) (le_of_not_gt positive)
    have strictBound : (c.natAbs : ℚ) < (capacity : ℚ) := by
      exact_mod_cast hc
    have below : (capacity : ℚ) < (capacity : ℚ) := calc
      (capacity : ℚ) = (c : ℚ) * (10 : ℚ) ^ e := value.symm
      _ ≤ (c.natAbs : ℚ) * (10 : ℚ) ^ e :=
        mul_le_mul_of_nonneg_right coefficientBound (zpow_nonneg (by decide) _)
      _ ≤ (c.natAbs : ℚ) * 1 := mul_le_mul_of_nonneg_left powerBound (Nat.cast_nonneg _)
      _ < (capacity : ℚ) := by simpa only [mul_one] using strictBound
    exact (lt_irrefl _) below

theorem maximumPlusOneUnrepresentable :
    requiredValue .Add maxCoefficient (decimal 1) = (capacity : ℚ) ∧
    AllowedResult (requiredValue .Add maxCoefficient (decimal 1)) (.Err .Unrepresentable) := by
  have value : requiredValue .Add maxCoefficient (decimal 1) = (capacity : ℚ) := by
    decide +kernel
  refine ⟨value, ?_⟩
  unfold AllowedResult
  rw [value]
  exact capacityDoesNotFit

#print axioms negativeZero
#print axioms equivalentOperands
#print axioms subtractionDirection
#print axioms signedFractionProduct
#print axioms rejectsConstantZero
#print axioms rejectsAlwaysUnrepresentable
#print axioms rejectsAdditionOnly
#print axioms wideSumFitsAfterNormalization
#print axioms wideProductFitsAfterNormalization
#print axioms maximumPlusOneUnrepresentable

end Feelite.ExactDecimalArithmeticChecks
