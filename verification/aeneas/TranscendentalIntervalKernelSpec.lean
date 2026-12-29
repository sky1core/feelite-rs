import TranscendentalIntervalKernelMath
import AggregateDecimalDownshiftSpec
import SignedSumAccumulatorSpec

/-!
Interface of the exp/log kernel soundness proof: the value read from word arrays, the
contracts assumed for opaque functions, and the word-level statements that connect the
extracted functions to the natural-number interval model of `TranscendentalIntervalKernelMath`.
-/

namespace Feelite.TranscendentalIntervalKernelSpec

open Aeneas Aeneas.Std
open DivisionCorePremises (wordsValue radix capacity DivWordFn CombineFn)
open DivisionSpec (FixedExactDecimal exactValue decimalValue)
open TranscendentalIntervalKernelMath (NI U up)
open feelite_decnum
open feelite_decnum.fixed_exp_log

abbrev W7 := Array U64 7#usize
abbrev W14 := Array U64 14#usize

def V {n : Usize} (a : Array U64 n) : ℕ := wordsValue a.val

def toNI (i : Interval) : NI := ⟨V i.lo, V i.hi⟩

/-- Exclusive bound of a seven-word value. -/
def cap : ℕ := radix ^ 7

/-! ### Contracts for opaque functions -/

/-- `radix_carry::combine_equal_width` on equal widths: addition and subtraction with the
propagated carry or borrow. -/
def Combine (f : CombineFn) : Prop :=
  ∀ a b : Slice U64, a.val.length = b.val.length →
    (∃ c out, f a b .Add = .ok (c, out) ∧ out.val.length = a.val.length ∧
      wordsValue out.val + (if c then radix ^ a.val.length else 0) =
        wordsValue a.val + wordsValue b.val) ∧
    (∃ c out, f a b .Subtract = .ok (c, out) ∧ out.val.length = a.val.length ∧
      wordsValue out.val + wordsValue b.val =
        wordsValue a.val + (if c then radix ^ a.val.length else 0))

/-- `div_word::div_word_in_place` for any nonzero divisor. -/
def DivideWord (f : DivWordFn) : Prop :=
  ∀ (words : Slice U64) (d : U64), 0 < d.val →
    ∃ r q, f words d = .ok (r, q) ∧ q.val.length = words.val.length ∧
      wordsValue words.val = wordsValue q.val * d.val + r.val ∧ r.val < d.val

abbrev MulFn := Slice U64 → Slice U64 → Slice U64 → Result (Slice U64)

/-- `fixed_exact::normalized::mul_active` into a zeroed destination of the joint width. -/
def Multiply (f : MulFn) : Prop :=
  ∀ a b out : Slice U64, out.val.length = a.val.length + b.val.length →
    (∀ w ∈ out.val, w.val = 0) →
    ∃ r, f a b out = .ok r ∧ r.val.length = out.val.length ∧
      wordsValue r.val = wordsValue a.val * wordsValue b.val

/-- `u64::carrying_mul_add` with a zero addend. -/
def MulAdd (f : U64 → U64 → U64 → U64 → Result (U64 × U64)) : Prop :=
  ∀ a b c : U64, ∃ low high, f a b c 0#u64 = .ok (low, high) ∧
    low.val + high.val * radix = a.val * b.val + c.val

def IsGe (f : Ordering → Result Bool) : Prop :=
  ∀ o, f o = .ok (decide (o ≠ .lt))

/-! ### Word-level statements

Each statement says that an extracted function returns normally and computes the
natural-number operation, provided the mathematical result fits seven words. -/

def AddStatement : Prop :=
  Combine radix_carry.combine_equal_width.byOp →
  ∀ a b : W7, V a + V b < cap →
    ∃ r, grid_add a b = .ok r ∧ V r = V a + V b

def SubStatement : Prop :=
  Combine radix_carry.combine_equal_width.byOp →
  ∀ a b : W7, ∃ r, nonnegative_difference a b = .ok r ∧ V r = V a - V b

def MulWordStatement : Prop :=
  MulAdd core.num.U64.carrying_mul_add →
  ∀ (a : W7) (n : U64), V a * n.val < cap →
    ∃ r, mul_word a n = .ok r ∧ V r = V a * n.val

def PlusStatement : Prop :=
  Combine radix_carry.combine_equal_width.byOp →
  ∀ a b : Interval, V a.lo + V b.lo < cap → V a.hi + V b.hi < cap →
    ∃ r, a.plus b = .ok r ∧ toNI r = TranscendentalIntervalKernelMath.plus (toNI a) (toNI b)

def MinusStatement : Prop :=
  Combine radix_carry.combine_equal_width.byOp →
  ∀ a b : Interval, ∃ r, a.nonnegative_minus b = .ok r ∧
    toNI r = TranscendentalIntervalKernelMath.minus (toNI a) (toNI b)

def TimesWordStatement : Prop :=
  MulAdd core.num.U64.carrying_mul_add →
  ∀ (a : Interval) (n : U64), V a.lo * n.val < cap → V a.hi * n.val < cap →
    ∃ r, a.times_word n = .ok r ∧ toNI r = TranscendentalIntervalKernelMath.mulWord (toNI a) n.val

def DividedByWordStatement : Prop :=
  DivideWord div_word.div_word_in_place →
  ∀ (a : Interval) (d : U64), 0 < d.val → V a.hi + 1 < cap →
    ∃ r, a.divided_by_word d = .ok r ∧ toNI r = TranscendentalIntervalKernelMath.divWord (toNI a) d.val

def CompareStatement : Prop :=
  SignedSumAccumulatorSpec.Comparison →
  ∀ a b : W7, payload.compare_equal_width core.cmp.OrdU64 a.to_slice b.to_slice =
    .ok (compare (V a) (V b))

def TimesStatement : Prop :=
  AggregateDecimalDownshiftSpec.Contracts → Multiply fixed_exact.normalized.mul_active →
  ∀ a b : Interval,
    (TranscendentalIntervalKernelMath.times (toNI a) (toNI b)).lo < cap →
    (TranscendentalIntervalKernelMath.times (toNI a) (toNI b)).hi < cap →
    ∃ r, a.times b = .ok r ∧ toNI r = TranscendentalIntervalKernelMath.times (toNI a) (toNI b)

def DividedByStatement : Prop :=
  SignedSumAccumulatorSpec.Comparison → Combine radix_carry.combine_equal_width.byOp →
  Multiply fixed_exact.normalized.mul_active →
  ∀ a b : Interval, 0 < V b.lo → 0 < V b.hi →
    (TranscendentalIntervalKernelMath.divBy (toNI a) (toNI b)).lo < cap →
    (TranscendentalIntervalKernelMath.divBy (toNI a) (toNI b)).hi < cap →
    ∃ r, a.divided_by b = .ok r ∧ toNI r = TranscendentalIntervalKernelMath.divBy (toNI a) (toNI b)

/-- `scaled_input` when the coefficient is multiplied by a power of ten. -/
def ScaleUpStatement : Prop :=
  SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted →
  ∀ (w : W7) (e : I128), -100 ≤ e.val → e.val < 2 ^ 63 →
    V w * 10 ^ (100 + e.val).toNat < cap →
    ∃ i, scaled_input w e = .ok i ∧
      V i.lo = V w * 10 ^ (100 + e.val).toNat ∧ V i.hi = V i.lo

/-- `scaled_input` when decimal digits below the grid are discarded. -/
def ScaleDownStatement : Prop :=
  AggregateDecimalDownshiftSpec.Contracts →
  ∀ (w : W7) (e : I128), e.val < -100 → -(2 ^ 63 : Int) ≤ e.val →
    let k := (-(100 + e.val)).toNat
    ∃ i, scaled_input w e = .ok i ∧
      V i.lo = V w / 10 ^ k ∧ V i.hi = up (V w) (10 ^ k)

/-- Half-even rounding of `n / t` as a natural number. -/
def halfEven (n t : ℕ) : ℕ :=
  AggregateDecimalDownshiftSpec.rounded (n / t) (AggregateDecimalDownshiftSpec.up (n / t) (n % t) t)

theorem halfEven_le_div_add_two (n t : ℕ) : halfEven n t ≤ n / t + 2 := by
  unfold halfEven AggregateDecimalDownshiftSpec.rounded
  split <;> omega

def RoundedLowerStatement : Prop :=
  AggregateDecimalDownshiftSpec.Contracts →
  ∀ (lower : W7) (d : Usize), 2 ≤ d.val →
    ∃ tick, rounded_lower lower d = .ok tick ∧
      V tick = halfEven (V lower) (10 ^ d.val)

def RoundExpStatement : Prop :=
  AggregateDecimalDownshiftSpec.Contracts → SumDecimalAlignmentSpec.ContractsFor SumDecimalAlignmentSpec.extracted →
  SignedSumAccumulatorSpec.Comparison →
  ∀ (lower : W7) (decade : I128) (scale : I32) (positive : Bool),
    0 ≤ scale.val → scale.val ≤ 38 → -64 ≤ decade.val → decade.val ≤ 60 →
    let t := 10 ^ (100 - decade.val - scale.val).toNat
    ∃ tick : W7, V tick = halfEven (V lower) t ∧
      round_exp lower decade scale positive =
        if positive ∧ 10 ^ (38 + scale.val).toNat ≤ V tick then
          .ok (.Err .MagnitudeOverflow)
        else Std.bind (store_rounded_interval tick scale false) (fun stored =>
          Std.bind (fixed_exact.normalized.FixedExactDecimal.without_padding stored)
            (fun y => .ok (.Ok y)))

/-- The magnitude guard of `decimal_exp`: the comparison of a nonzero input against 100. -/
def GuardStatement : Prop :=
  DivisionCorePremises.Contracts →
  (∀ x y : I64, ∃ z, core.num.I64.abs_diff x y = .ok z ∧
    z.val = (x.val - y.val).natAbs) →
  ∀ x : FixedExactDecimal, DivisionSpec.coefficientValue x.coefficient ≠ 0 →
    ∃ r, fixed_compare.fixed_parts_order (x.coefficient, x.exponent, false)
        (Array.make 4#usize [100#u64, 0#u64, 0#u64, 0#u64], 0#i64, false) = .ok r ∧
      (0 ≤ r.val ↔ (100 : ℚ) ≤ decimalValue (DivisionSpec.coefficientValue x.coefficient) x.exponent.val)

end Feelite.TranscendentalIntervalKernelSpec
