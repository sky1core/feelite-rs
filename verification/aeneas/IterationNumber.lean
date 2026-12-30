import IterationProbe
import Mathlib.Algebra.Order.Field.Rat

namespace Feelite.IterationNumber

open Aeneas Aeneas.Std IterationExtract
open IterationExtract.number
open IterationExtract.feelite_decnum.fixed_exact.normalized (FixedExactDecimal)

abbrev Pointer := IterationExtract.alloc.rcs.arc.Arc WideNumber

noncomputable def deref : Pointer → Result WideNumber :=
  IterationExtract.alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global

def WideReads : Prop := ∀ p : Pointer, deref p = .ok p.val

def IsNarrow : Number → Prop
  | .Narrow _ => True
  | .Wide _ => False

def narrowNegative : NarrowFlags → Bool
  | .Positive | .PositiveOverflow | .PositiveFractionalPrecision | .PositivePrecision => false
  | .Negative | .NegativeOverflow | .NegativeFractionalPrecision | .NegativePrecision => true

def narrowDomain : NarrowFlags → core.result.Result Unit render_segments.DigitDomain
  | .Positive | .Negative => .Ok ()
  | .PositiveOverflow | .NegativeOverflow => .Err .Overflow
  | .PositiveFractionalPrecision | .NegativeFractionalPrecision => .Err .FractionalPrecision
  | .PositivePrecision | .NegativePrecision => .Err .Precision

def stored (n : Number) : FixedExactDecimal × core.result.Result Unit render_segments.DigitDomain :=
  match n with
  | .Narrow n =>
    (⟨Array.make 4#usize (n.coefficient.val ++ [0#u64, 0#u64]),
      ⟨BitVec.ofInt 64 n.exponent.val⟩, narrowNegative n.flags⟩, narrowDomain n.flags)
  | .Wide p => (p.val.numeric, p.val.public_domain)

def endpointValue (n : Number) : ℚ :=
  let d := (stored n).1
  (if d.negative then -1 else 1) *
    (d.coefficient.val.foldr (fun word higher => word.val + 2^64 * higher) 0 : ℕ) *
    (10 : ℚ)^d.exponent.val

def UnsignedAbsPremise (f : I64 → Result U64) : Prop :=
  ∀ v : I64, ∃ m : U64, f v = .ok m ∧ m.val = v.val.natAbs

abbrev UnsignedAbs := UnsignedAbsPremise IterationExtract.core.num.I64.unsigned_abs

def Encodes (n : Number) (k : Int) : Prop :=
  (stored n).2 = .Ok () ∧ (stored n).1.exponent.val = 0 ∧
    (stored n).1.negative = decide (k < 0) ∧
    ∃ w : U64, w.val = k.natAbs ∧
      (stored n).1.coefficient = Array.make 4#usize [w, 0#u64, 0#u64, 0#u64]

theorem exact_integer :
    UnsignedAbs → ∀ x : I64, ∃ n, number.Number.from_i64 x = .ok n ∧ Encodes n x.val := by
  intro abs x
  obtain ⟨w, magnitude, hw⟩ := abs x
  let wide := core.convert.num.FromU128U64.from w
  have hwide : wide.val = w.val := by
    change (UScalar.cast .U128 w).val = _
    exact U64.cast_U128_val_eq w
  have low : UScalar.cast .U64 wide = w := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, hwide, Nat.mod_eq_of_lt]
    exact w.bv.isLt
  have high : (wide >>> 64#i32 : Result U128) = .ok 0#u128 := by
    change UScalar.shiftRight_IScalar wide 64#i32 = _
    simp only [UScalar.shiftRight_IScalar, show 0 ≤ (64#i32).val by decide,
      UScalar.shiftRight, show (64#i32).toNat = 64 from rfl,
      show 64 < UScalarTy.U128.numBits by decide, ite_true]
    apply congrArg Result.ok
    apply UScalar.eq_of_val_eq
    change (wide.bv >>> (64 : Nat)).toNat = 0
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show wide.bv.toNat = w.val from hwide]
    exact Nat.div_eq_of_lt w.bv.isLt
  let flags := if x.val < 0 then NarrowFlags.Negative else NarrowFlags.Positive
  have run : number.Number.from_i64 x =
      .ok (.Narrow ⟨flags, 0#i32, Array.make 2#usize [w, 0#u64]⟩) := by
    simp only [number.Number.from_i64, magnitude, Std.bind_ok, lift,
      ← show wide = core.convert.num.FromU128U64.from w from rfl,
      number.Number.from_parsed_literal, low, high,
      show UScalar.cast .U64 (0#u128) = 0#u64 from rfl,
      number.NarrowNumber.new, number.NarrowFlags.new]
    by_cases neg : x.val < 0
    · simp [flags, neg, show x < 0#i64 from neg]
    · simp [flags, neg, show ¬ x < 0#i64 from neg]
  refine ⟨_, run, ?_⟩
  by_cases neg : x.val < 0 <;>
    exact ⟨by simp [stored, flags, neg, narrowDomain], rfl,
      by simp [stored, flags, neg, narrowNegative], w, hw, rfl⟩

end Feelite.IterationNumber

set_option pp.fullNames true in
#print axioms Feelite.IterationNumber.exact_integer
