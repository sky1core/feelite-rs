import TranscendentalIntervalKernelPipe

/-!
Target theorem of the `decimal_exp` kernel: the returned tick is within two quanta of the
exact exponential, and the overflow error is returned exactly when the exact result, or
its half-even rounding at the scale, reaches `10^38`.
-/

namespace Feelite.TranscendentalIntervalGuard

open Aeneas Aeneas.Std

def FirstMutEmpty (f : Slice U64 → Result (Option U64 × (Option U64 → Slice U64))) : Prop :=
  ∀ s, s.val = [] → ∃ back, f s = .ok (none, back)

end Feelite.TranscendentalIntervalGuard

namespace Feelite.TranscendentalIntervalKernelFinal

open Aeneas Aeneas.Std
open DivisionSpec (FixedExactDecimal exactValue decimalValue)
open TranscendentalIntervalKernelSpec (Combine DivideWord Multiply MulAdd IsGe)
open TranscendentalIntervalGuard (FirstMutEmpty)
open TranscendentalIntervalKernelCore (mag)
open feelite_decnum
open feelite_decnum.fixed_exp_log (FixedExpLogError decimal_exp)

/-- The exact exponential of the input in units of the quantum `10^-s`. -/
noncomputable def ticks (x : FixedExactDecimal) (s : ℕ) : ℝ :=
  Real.exp ((exactValue x : ℚ) : ℝ) * 10 ^ s

/-- Smallest value of `ticks` whose half-even rounding reaches `10^(38+s)`. -/
noncomputable def limit (s : ℕ) : ℝ := (10 : ℝ) ^ (38 + s) - 1 / 2

def Outcome (x : FixedExactDecimal) (s : DecimalScale) : Prop :=
  ∃ r, decimal_exp x s = .ok r ∧
    match r with
    | .Ok y => ticks x s.val < limit s.val ∧
        ∃ k : ℕ, exactValue y = decimalValue k (-(s.val : ℤ)) ∧
          |(k : ℝ) - ticks x s.val| ≤ 2 ∧ (exactValue x = 0 → k = 10 ^ s.val)
    | .Err error => error = FixedExpLogError.MagnitudeOverflow ∧ limit s.val ≤ ticks x s.val

/-- Contracts assumed for functions whose bodies are not part of the extracted model. -/
structure Premises : Prop where
  drop : AggregateDecimalDownshiftSpec.Contracts
  align : SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted
  comparison : SignedSumAccumulatorSpec.Comparison
  combine : Combine radix_carry.combine_equal_width.byOp
  divideWord : DivideWord div_word.div_word_in_place
  absDiff : ∀ x y : I64, ∃ z, core.num.I64.abs_diff x y = .ok z ∧
    z.val = (x.val - y.val).natAbs
  fromU32 : ∀ x : U32, ∃ z, I64.Insts.CoreConvertFromU32.from x = .ok z ∧ z.val = (x.val : ℤ)
  multiply : Multiply fixed_exact.normalized.mul_active
  mulAdd : MulAdd core.num.U64.carrying_mul_add
  isGe : IsGe core.cmp.Ordering.is_ge
  firstMut : FirstMutEmpty core.slice.Slice.first_mut
  scaleOf : ∀ x : U8, ∃ y, I32.Insts.CoreConvertFromU8.from x = .ok y ∧ y.val = (x.val : ℤ)

/-- No stored input lies so close above the overflow boundary that the enclosure of the
kernel cannot separate it: a coefficient below `2^256` puts every input near the boundary
on the grid `10^-75`. -/
def Separated : Prop :=
  ∀ (c : ℕ) (e : ℤ) (s : ℕ), c < 2 ^ 256 → s ≤ 38 →
    Real.exp (mag c e) * 10 ^ s ≤ limit s + 69138 / 10 ^ (63 - s) →
    Real.exp (mag c e) * 10 ^ s < limit s

def ExpKernelSound : Prop :=
  Premises → ∀ (x : FixedExactDecimal) (s : DecimalScale), s.val ≤ 38 → Outcome x s

end Feelite.TranscendentalIntervalKernelFinal
