import TranscendentalIntervalKernelFinal
import LogIntervalKernelFinal
import DivisionSpecIndependent

/-!
Target statements for the `decimal_exp` and `decimal_log` kernels. GENERAL accuracy
uses a quantum of 10^-s for 0 ≤ s ≤ 38. Finite exact results have no tolerance;
only a non-terminating true value allows a two-quantum deviation without opposite sign.
For exp, the magnitude overflow rule takes precedence over that tolerance. The
public boundary checks the returned candidate without changing its value.

* When the true value is a finite decimal, the returned tick is its half-even rounding at
  the scale, which is the value itself when it has at most that many fractional digits.
* The returned tick is within two quanta of the true value and never has the
  opposite sign.
* `decimal_exp` reports a magnitude overflow exactly when the true value reaches the
  half-even rounding boundary of the public magnitude limit.
* Every stored representation of one decimal value gives the same result.
-/

namespace Feelite.ExpLogAccuracySpec

open Aeneas Aeneas.Std
open DivisionSpec (FixedExactDecimal coefficientValue exactValue decimalValue)
open TranscendentalIntervalKernelSpec (Combine DivideWord Multiply MulAdd IsGe)
open TranscendentalIntervalGuard (FirstMutEmpty)
open LogIntervalKernelSpec (Digits UnsignedAbs)
open DivisionSpecIndependent (HalfEvenNearest)
open feelite_decnum
open feelite_decnum.fixed_exp_log

/-- A finite decimal: an integer divided by a power of ten. -/
def FiniteDecimal (w : ℚ) : Prop := ∃ (m : ℤ) (d : ℕ), w = m / 10 ^ d

def ExpContract (x : FixedExactDecimal) (s : DecimalScale) : Prop :=
  ∃ r, decimal_exp x s = .ok r ∧
    match r with
    | .Ok y => TranscendentalIntervalKernelFinal.ticks x s.val < TranscendentalIntervalKernelFinal.limit s.val ∧
        ∃ k : ℕ, exactValue y = decimalValue k (-(s.val : ℤ)) ∧
          (∀ w : ℚ, FiniteDecimal w → Real.exp ((exactValue x : ℚ) : ℝ) = (w : ℝ) →
            HalfEvenNearest (w * 10 ^ s.val) k) ∧
          |(k : ℝ) - TranscendentalIntervalKernelFinal.ticks x s.val| ≤ 2
    | .Err error => error = FixedExpLogError.MagnitudeOverflow ∧
        TranscendentalIntervalKernelFinal.limit s.val ≤ TranscendentalIntervalKernelFinal.ticks x s.val

def LogContract (x : FixedExactDecimal) (s : DecimalScale) : Prop :=
  ∃ y, decimal_log x s = .ok y ∧
    ∃ k : ℤ, exactValue y = decimalValue k (-(s.val : ℤ)) ∧
      (∀ w : ℚ, FiniteDecimal w → Real.log ((exactValue x : ℚ) : ℝ) = (w : ℝ) →
        HalfEvenNearest (w * 10 ^ s.val) k) ∧
      |(k : ℝ) - LogIntervalKernelFinal.ticks x s.val| ≤ 2 ∧
      (0 < LogIntervalKernelFinal.ticks x s.val → 0 ≤ k) ∧ (LogIntervalKernelFinal.ticks x s.val < 0 → k ≤ 0)

structure Premises : Prop where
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
  scaleOf : ∀ x : U8, ∃ y, I32.Insts.CoreConvertFromU8.from x = .ok y ∧ y.val = (x.val : ℤ)

structure ExpPremises : Prop extends Premises where
  firstMut : FirstMutEmpty core.slice.Slice.first_mut

structure LogPremises : Prop extends Premises where
  digits : Digits decimal_limb.Uint256.digits
  unsignedAbs : UnsignedAbs core.num.I128.unsigned_abs

def ExpKernelContract : Prop :=
  ExpPremises → ∀ (x : FixedExactDecimal) (s : DecimalScale), s.val ≤ 38 → ExpContract x s

/-- The input of `decimal_log` is a `PositiveDecimal`: a stored decimal with a nonzero
coefficient and no sign. -/
def LogKernelContract : Prop :=
  LogPremises → ∀ (x : FixedExactDecimal) (s : DecimalScale),
    coefficientValue x.coefficient ≠ 0 → x.negative = false → s.val ≤ 38 → LogContract x s

def ExpSame : Prop :=
  SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted → SignedSumAccumulatorSpec.Comparison →
    DivideWord div_word.div_word_in_place → MulAdd core.num.U64.carrying_mul_add →
    FirstMutEmpty core.slice.Slice.first_mut →
    (∀ x y : I64, ∃ z, core.num.I64.abs_diff x y = .ok z ∧
      z.val = (x.val - y.val).natAbs) →
    ∀ (x y : FixedExactDecimal) (s : DecimalScale),
    exactValue x = exactValue y → decimal_exp x s = decimal_exp y s

def LogSame : Prop :=
  SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted → Digits decimal_limb.Uint256.digits →
    ∀ (x y : FixedExactDecimal) (s : DecimalScale),
    coefficientValue x.coefficient ≠ 0 → x.negative = false → y.negative = false →
    exactValue x = exactValue y → decimal_log x s = decimal_log y s

end Feelite.ExpLogAccuracySpec
