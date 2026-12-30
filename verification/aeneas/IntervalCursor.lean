import LinearInterval
import BoundaryCallerPremises
import RestatementView

namespace Feelite.IntervalCursor

open Aeneas Aeneas.Std
open OperandCall.value (Value)
open LinearIntervalExtract.eval.source_eval (Iteration)
open LinearIntervalExtract.iteration (Cursor)
open feelite.number (Number NarrowFlags)
open RestatementView (stored)

noncomputable section

def Encodes (n : Number) (k : Int) : Prop :=
  (stored n).2 = .Ok () ∧ (stored n).1.exponent.val = 0 ∧ (stored n).1.negative = decide (k < 0) ∧
    ∃ w : U64, w.val = k.natAbs ∧
      (stored n).1.coefficient = Array.make 4#usize [w, 0#u64, 0#u64, 0#u64]

private theorem checked {T : Type} {result : Result T} {P : T → Prop}
    (proved : result ⦃ P ⦄) : ∃ value, result = .ok value ∧ P value := by
  cases result with
  | ret v => exact ⟨v, rfl, (WP.spec_ok v).1 proved⟩
  | vis effect continuation => simp only [WP.spec_vis] at proved
  | div => simp only [WP.spec_div] at proved

theorem exact_integer :
    BoundaryCallerPremises.UnsignedAbsPremise feelite.core.num.I64.unsigned_abs → ∀ x : I64, ∃ n, feelite.number.Number.from_i64 x = .ok n ∧ Encodes n x.val := by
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
  have run : feelite.number.Number.from_i64 x =
      .ok (.Narrow ⟨flags, 0#i32, Array.make 2#usize [w, 0#u64]⟩) := by
    simp only [feelite.number.Number.from_i64, magnitude, Std.bind_ok, lift,
      ← show wide = core.convert.num.FromU128U64.from w from rfl,
      feelite.number.Number.from_parsed_literal, low, high,
      show UScalar.cast .U64 (0#u128) = 0#u64 from rfl,
      feelite.number.NarrowNumber.new, feelite.number.NarrowFlags.new]
    by_cases neg : x.val < 0
    · simp [flags, neg, show x < 0#i64 from neg]
    · simp [flags, neg, show ¬ x < 0#i64 from neg]
  refine ⟨_, run, ?_⟩
  by_cases neg : x.val < 0 <;>
    exact ⟨by simp [RestatementView.stored, RestatementView.narrowFields, flags, neg,
        RestatementView.narrowDomain], rfl,
      by simp [RestatementView.stored, RestatementView.narrowFields, flags, neg,
        RestatementView.narrowNegative], w, hw, rfl⟩

theorem stop (row : Iteration) (next upper : I64) (cursor : row.cursor = .Inclusive next upper)
    (pastUpper : upper.val < next.val) :
    row.next = .ok (none, row) := by
  have past : ¬ next ≤ upper := by
    rw [IScalar.le_equiv]
    omega
  simp only [Iteration.next, cursor, ite_eq_right past]

theorem advance (abs : BoundaryCallerPremises.UnsignedAbsPremise feelite.core.num.I64.unsigned_abs)
    (row : Iteration) (next upper : I64) (cursor : row.cursor = .Inclusive next upper)
    (lower : -(10 ^ 18 : Int) < next.val) (upperBound : upper.val < 10 ^ 18) (inside : next.val ≤ upper.val) :
    ∃ n queued successor,
      Encodes n next.val ∧ feelite.number.Number.from_i64 next = .ok n ∧
      successor.val = next.val + 1 ∧ queued.cursor = .Inclusive successor upper ∧
      queued.result = row.result ∧ row.next = .ok (some (.Number n), queued) := by
  have one : (1#i64).val = 1 := rfl
  have floor : I64.min ≤ next.val + (1#i64).val := by
    rw [I64.min_eq, one]
    omega
  have ceiling : next.val + (1#i64).val ≤ I64.max := by
    rw [I64.max_eq, one]
    omega
  obtain ⟨successor, added, amount⟩ := checked (I64.add_spec (x := next) (y := 1#i64) floor ceiling)
  obtain ⟨number, constructed, meaning⟩ := exact_integer abs next
  have within : next ≤ upper := inside
  let queued := {row with cursor := Cursor.Inclusive successor upper}
  refine ⟨number, queued, successor, meaning, constructed, ?_, rfl, rfl, ?_⟩
  · simpa only [one] using amount
  · simp only [Iteration.next, cursor, ite_eq_left within, added,
      LinearIntervalExtract.number.Number.from_i64, constructed, Std.bind_ok, queued]

def remainingCount (next upper : I64) : Nat := (upper.val - next.val + 1).toNat

def Remaining : Nat → Int → Iteration → Prop
  | 0, _, row => row.next = .ok (none, row)
  | count + 1, value, row =>
    ∃ number queued, Encodes number value ∧ queued.result = row.result ∧
      row.next = .ok (some (.Number number), queued) ∧
      ∀ output, Remaining count (value + 1) {queued with result := output}

theorem inclusive_rows (abs : BoundaryCallerPremises.UnsignedAbsPremise feelite.core.num.I64.unsigned_abs)
    (row : Iteration) (next upper : I64)
    (cursor : row.cursor = .Inclusive next upper)
    (lower : -(10 ^ 18 : Int) < next.val) (upperBound : upper.val < 10 ^ 18) :
    Remaining (remainingCount next upper) next.val row := by
  generalize length : remainingCount next upper = remaining
  induction remaining generalizing next row with
  | zero =>
    unfold remainingCount at length
    exact stop row next upper cursor (by omega)
  | succ remaining recurse =>
    have inside : next.val ≤ upper.val := by unfold remainingCount at length; omega
    obtain ⟨number, queued, successor, encodes, _, advanced, atSuccessor, same, run⟩ :=
      advance abs row next upper cursor lower upperBound inside
    refine ⟨number, queued, encodes, same, run, ?_⟩
    intro output
    rw [← advanced]
    exact recurse {queued with result := output} successor atSuccessor (by omega) (by
      unfold remainingCount at length ⊢
      omega)

end
end Feelite.IntervalCursor
