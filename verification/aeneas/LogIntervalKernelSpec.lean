import LogIntervalKernelPipe
import RoundedIntervalStore

/-!
Interface of the `decimal_log` kernel soundness proof: contracts assumed for opaque
functions and the statements that connect the extracted functions to the
natural-number model of `LogIntervalKernelMath` and `LogIntervalKernelPipe`.
-/

namespace Feelite.LogIntervalKernelSpec

open Aeneas Aeneas.Std
open DivisionCorePremises (capacity)
open DivisionSpec (coefficientValue exactValue decimalValue)
open TranscendentalIntervalKernelMath (NI U)
open TranscendentalIntervalKernelSpec
open LogIntervalKernelMath (atanhTwice logMantissa Halved)
open feelite_decnum
open feelite_decnum.fixed_exp_log

/-! ### Contracts for opaque functions -/

/-- `Uint256::digits` of a nonzero coefficient: the number of decimal digits. -/
def Digits (f : Uint256 → Result I64) : Prop :=
  ∀ c : Uint256, coefficientValue c ≠ 0 →
    ∃ d, f c = .ok d ∧ 1 ≤ d.val ∧
      10 ^ (d.val.toNat - 1) ≤ coefficientValue c ∧ coefficientValue c < 10 ^ d.val.toNat

/-- `i128::unsigned_abs`. -/
def UnsignedAbs (f : I128 → Result U128) : Prop :=
  ∀ v : I128, ∃ r, f v = .ok r ∧ r.val = v.val.natAbs

/-! ### Word-level statements -/

def AtanhStatement : Prop :=
  AggregateDecimalDownshiftSpec.Contracts → Multiply fixed_exact.normalized.mul_active →
  MulAdd core.num.U64.carrying_mul_add → Combine radix_carry.combine_equal_width.byOp →
  DivideWord div_word.div_word_in_place →
  ∀ z : Interval, V z.lo ≤ U → V z.hi ≤ U →
    ∃ r, atanh_twice z = .ok r ∧ toNI r = atanhTwice (toNI z) 112

def LogMantissaStatement : Prop :=
  AggregateDecimalDownshiftSpec.Contracts → SignedSumAccumulatorSpec.Comparison → Multiply fixed_exact.normalized.mul_active →
  MulAdd core.num.U64.carrying_mul_add → Combine radix_carry.combine_equal_width.byOp →
  DivideWord div_word.div_word_in_place →
  ∀ m : Interval, U ≤ V m.lo → V m.lo ≤ V m.hi → V m.hi ≤ V m.lo + 2 → V m.lo < 2 * U →
    ∃ r, log_mantissa m = .ok r ∧ toNI r = logMantissa (toNI m)

/-- One of the three extracted copies of the halving loop of `log_interval`, started at
an exact mantissa in `[1, 10)` with no halvings counted. -/
def HalveStatement (loop : Interval → W7 → U64 → Result (W7 × W7 × U64)) : Prop :=
  SignedSumAccumulatorSpec.Comparison → IsGe core.cmp.Ordering.is_ge →
  DivideWord div_word.div_word_in_place →
  ∀ (m : Interval) (two : W7), V two = 2 * U → V m.hi = V m.lo → U ≤ V m.lo →
    V m.lo < 10 * U →
    ∃ lo hi twos, loop m two 0#u64 = .ok (lo, hi, twos) ∧
      Halved ⟨V m.lo, V m.lo⟩ ⟨V lo, V hi⟩ twos.val ∧ V lo < 2 * U

/-- The rounding tail of `decimal_log` for a magnitude enclosure in grid units. -/
def RoundLogStatement : Prop :=
  AggregateDecimalDownshiftSpec.Contracts → RoundedIntervalStore.Premises →
  ∀ (value : Interval) (scale : I32) (negative : Bool), 0 ≤ scale.val → scale.val ≤ 38 →
    let tick := halfEven (V value.lo) (10 ^ (100 - scale.val).toNat)
    tick < capacity →
    ∃ y, (do
        let discarded ← discarded_places 0#i128 scale
        let rounded ← rounded_lower value.lo discarded
        let stored ← store_rounded_interval rounded scale negative
        fixed_exact.normalized.FixedExactDecimal.without_padding stored) = .ok y ∧
      exactValue y = decimalValue (if negative then -(tick : ℤ) else (tick : ℤ)) (-scale.val)

end Feelite.LogIntervalKernelSpec
