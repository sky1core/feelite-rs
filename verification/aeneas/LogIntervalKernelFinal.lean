import LogIntervalKernelSpec

/-!
Target theorem of the `decimal_log` kernel: for a positive input the returned tick is
within two quanta of the exact natural logarithm, its sign is not opposite to the sign of
the logarithm, and the logarithm of one is exactly zero.
-/

namespace Feelite.LogIntervalKernelFinal

open Aeneas Aeneas.Std
open DivisionSpec (FixedExactDecimal coefficientValue exactValue decimalValue)
open TranscendentalIntervalKernelSpec (Combine DivideWord Multiply MulAdd IsGe)
open LogIntervalKernelSpec
open feelite_decnum
open feelite_decnum.fixed_exp_log (decimal_log)

/-- The exact logarithm of the input in units of the quantum `10^-s`. -/
noncomputable def ticks (x : FixedExactDecimal) (s : ℕ) : ℝ :=
  Real.log ((exactValue x : ℚ) : ℝ) * 10 ^ s

def Outcome (x : FixedExactDecimal) (s : DecimalScale) : Prop :=
  ∃ y, decimal_log x s = .ok y ∧
    ∃ k : ℤ, exactValue y = decimalValue k (-(s.val : ℤ)) ∧
      |(k : ℝ) - ticks x s.val| ≤ 2 ∧
      (0 < ticks x s.val → 0 ≤ k) ∧ (ticks x s.val < 0 → k ≤ 0) ∧
      (exactValue x = 1 → k = 0)

/-- Contracts assumed for functions whose bodies are not part of the extracted model. -/
structure Premises : Prop where
  drop : AggregateDecimalDownshiftSpec.Contracts
  align : SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted
  comparison : SignedSumAccumulatorSpec.Comparison
  combine : Combine radix_carry.combine_equal_width.byOp
  divideWord : DivideWord div_word.div_word_in_place
  padding : DecimalPadding.RemovesZeros DivisionSpec.coefficientValue
    decimal_factors.Uint256.remove_decimal_padding
  absDiff : ∀ x y : I64, ∃ z, core.num.I64.abs_diff x y = .ok z ∧
    z.val = (x.val - y.val).natAbs
  fromU32 : ∀ x : U32, ∃ z, I64.Insts.CoreConvertFromU32.from x = .ok z ∧ z.val = (x.val : ℤ)
  multiply : Multiply fixed_exact.normalized.mul_active
  mulAdd : MulAdd core.num.U64.carrying_mul_add
  isGe : IsGe core.cmp.Ordering.is_ge
  digits : Digits decimal_limb.Uint256.digits
  unsignedAbs : UnsignedAbs core.num.I128.unsigned_abs
  scaleOf : ∀ x : U8, ∃ y, I32.Insts.CoreConvertFromU8.from x = .ok y ∧ y.val = (x.val : ℤ)

/-- The input of `decimal_log` is a `PositiveDecimal`: a stored decimal with a nonzero
coefficient and no sign. -/
def LogKernelSound : Prop :=
  Premises → ∀ (x : FixedExactDecimal) (s : DecimalScale),
    coefficientValue x.coefficient ≠ 0 → x.negative = false → s.val ≤ 38 → Outcome x s

end Feelite.LogIntervalKernelFinal
