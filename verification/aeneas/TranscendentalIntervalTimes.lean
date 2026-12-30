import TranscendentalIntervalKernelSpec
import AggregateDecimalDownshiftDiscard
import AggregateDecimalDownshiftMid
import DivisionIncrement

namespace Feelite.TranscendentalIntervalTimes

open Aeneas Aeneas.Std
open DivisionCorePremises (radix wordsValue)
open DivisionProof (slice_array_val words_append increment_slice_correct)
open TranscendentalIntervalKernelMath (U U_pos up floor_le_up)
open TranscendentalIntervalKernelSpec
open feelite_decnum feelite_decnum.fixed_exp_log
open fixed_exp_log.Interval.times.closure.Insts.CoreOpsFunctionFnPairArrayU647ArrayU647PairArrayU647Bool (call)

private theorem wide_product_correct (multiply : Multiply fixed_exact.normalized.mul_active)
    (a b : W7) : ∃ w, wide_product a b = .ok w ∧ V w = V a * V b := by
  let zero : W14 := Array.repeat 14#usize 0#u64
  have width : zero.to_slice.val.length = b.to_slice.val.length + a.to_slice.val.length := by
    rw [slice_array_val, slice_array_val, slice_array_val, zero.property, b.property, a.property]
    rfl
  have cleared : ∀ w ∈ zero.to_slice.val, w.val = 0 := by
    intro w hw
    rw [slice_array_val, Array.repeat_val] at hw
    rw [List.eq_of_mem_replicate hw]
    rfl
  obtain ⟨out, run, length, value⟩ := multiply b.to_slice a.to_slice zero.to_slice width cleared
  refine ⟨Array.from_slice zero out, ?_, ?_⟩
  · unfold wide_product
    simp only [Array.to_slice_mut, Std.lift, Std.bind_ok]
    change Std.bind (fixed_exact.normalized.mul_active b.to_slice a.to_slice zero.to_slice) _ = _
    rw [run, Std.bind_ok]
  · rw [slice_array_val, zero.property] at length
    rw [V, Array.from_slice_val _ _ length, value, slice_array_val, slice_array_val, Nat.mul_comm]
    rfl

private theorem grid_prefix_correct (n : W14) (fits : V n < cap) :
    ∃ q, grid_prefix n = .ok q ∧ V q = V n := by
  have length : n.val.length = 14 := n.property
  have takeLength : (n.val.take 7).length = 7 := by simp [length]
  have splitValue : V n = wordsValue (n.val.take 7) + cap * wordsValue (n.val.drop 7) := by
    unfold V
    conv_lhs => rw [← List.take_append_drop 7 n.val]
    rw [words_append, takeLength, cap]
  have highZero : wordsValue (n.val.drop 7) = 0 := by
    by_contra hn
    have lower := Nat.le_mul_of_pos_right cap (Nat.pos_of_ne_zero hn)
    omega
  have takeValue : wordsValue (n.val.take 7) = V n := by
    rw [splitValue, highZero, Nat.mul_zero, Nat.add_zero]
  rcases hn : n.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, rest⟩⟩⟩⟩⟩⟩⟩
  all_goals simp [hn] at length
  refine ⟨Array.make 7#usize [a, b, c, d, e, f, g], ?_, ?_⟩
  · simp only [grid_prefix, Array.index_usize, Array.getElem?_Usize_eq, hn,
      show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
      show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl,
      show (4#usize).val = 4 from rfl, show (5#usize).val = 5 from rfl,
      show (6#usize).val = 6 from rfl, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Std.bind_ok]
  · simpa only [hn, List.take_succ_cons, List.take_zero, V, Array.make_val] using takeValue

private theorem discard_nonzero (d : decimal_discard.Discard) (rem : Nat)
    (leading : AggregateDecimalDownshiftSpec.Leading 100 rem d.leading_two.val d.sticky) :
    d.nonzero = .ok (decide (rem ≠ 0)) :=
  AggregateDecimalDownshift.nonzeroFromLeading leading

private theorem endpoint_correct (discard : AggregateDecimalDownshiftSpec.Contracts)
    (multiply : Multiply fixed_exact.normalized.mul_active) (a b : W7)
    (fits : V a * V b / U < cap) :
    ∃ q, call () (a, b) = .ok (q, decide (V a * V b % U ≠ 0)) ∧ V q = V a * V b / U := by
  obtain ⟨product, runProduct, productValue⟩ := wide_product_correct multiply a b
  obtain ⟨d, out, runDiscard, length, _, rem, balance, remBound, leading⟩ :=
    AggregateDecimalDownshift.discard discard product.to_slice 100#u128 (by decide +kernel)
  rw [slice_array_val, product.property] at length
  rw [slice_array_val] at balance
  change V product = wordsValue out.val * U + rem at balance
  change rem < U at remBound
  change AggregateDecimalDownshiftSpec.Leading 100 rem d.leading_two.val d.sticky at leading
  have productSplit : V a * V b = U * wordsValue out.val + rem := by
    rw [Nat.mul_comm U, ← balance, productValue]
  have quotient : V a * V b / U = wordsValue out.val := by
    rw [productSplit, Nat.mul_add_div U_pos, Nat.div_eq_of_lt remBound, Nat.add_zero]
  have remainder : V a * V b % U = rem := by
    rw [productSplit, Nat.mul_add_mod, Nat.mod_eq_of_lt remBound]
  have runNonzero := discard_nonzero d rem leading
  let truncated := Array.from_slice product out
  have truncatedValue : V truncated = V a * V b / U := by
    rw [V, Array.from_slice_val _ _ length, quotient]
  obtain ⟨q, runPrefix, prefixValue⟩ := grid_prefix_correct truncated (truncatedValue ▸ fits)
  refine ⟨q, ?_, prefixValue.trans truncatedValue⟩
  have cast : IScalar.hcast .U128 GRID_DIGITS = 100#u128 := by decide +kernel
  unfold call
  change Std.bind (wide_product a b) _ = _
  rw [runProduct, Std.bind_ok]
  simp only [Array.to_slice_mut, Std.lift, cast, Std.bind_ok]
  change Std.bind (decimal_discard.discard product.to_slice 100#u128) _ = _
  rw [runDiscard, Std.bind_ok]
  change Std.bind d.nonzero (fun sticky => Std.bind (grid_prefix truncated)
    (fun q => .ok (q, sticky))) = _
  rw [runNonzero, Std.bind_ok, runPrefix, Std.bind_ok, remainder]

private theorem outward_correct (lo hi : W7) (sticky : Bool)
    (fits : V hi + (if sticky then 1 else 0) < cap) :
    ∃ r, outward lo hi sticky = .ok r ∧ V r.lo = V lo ∧
      V r.hi = V hi + (if sticky then 1 else 0) := by
  cases sticky with
  | false => exact ⟨⟨lo, hi⟩, rfl, rfl, by simp⟩
  | true =>
    change V hi + 1 < cap at fits
    obtain ⟨carry, out, run, length, value⟩ := increment_slice_correct hi.to_slice
    rw [slice_array_val, hi.property] at length value
    change wordsValue out.val + (if carry then cap else 0) = V hi + 1 at value
    have noCarry : carry = false := by
      cases carry with
      | false => rfl
      | true =>
        change wordsValue out.val + cap = V hi + 1 at value
        omega
    rw [noCarry] at run value
    refine ⟨⟨lo, Array.from_slice hi out⟩, ?_, rfl, ?_⟩
    · simp only [outward, ↓reduceIte, Array.to_slice_mut, Std.lift, Std.bind_ok]
      change Std.bind (radix_carry.add_one hi.to_slice) _ = _
      rw [run, Std.bind_ok]
      rfl
    · change V (Array.from_slice hi out) = V hi + 1
      rw [V, Array.from_slice_val _ _ length]
      simpa only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using value

theorem times : TimesStatement := by
  intro discard multiply a b lowFits highFits
  change V a.lo * V b.lo / U < cap at lowFits
  change up (V a.hi * V b.hi) U < cap at highFits
  obtain ⟨lo, runLo, loValue⟩ := endpoint_correct discard multiply a.lo b.lo lowFits
  obtain ⟨hi, runHi, hiValue⟩ := endpoint_correct discard multiply a.hi b.hi
    ((floor_le_up _ _).trans_lt highFits)
  have roundValue : V hi + (if decide (V a.hi * V b.hi % U ≠ 0) = true then 1 else 0) =
      up (V a.hi * V b.hi) U := by
    rw [hiValue]
    by_cases h : V a.hi * V b.hi % U = 0 <;> simp [up, h]
  obtain ⟨r, runOutward, rLo, rHi⟩ :=
    outward_correct lo hi (decide (V a.hi * V b.hi % U ≠ 0)) (roundValue ▸ highFits)
  refine ⟨r, ?_, ?_⟩
  · simp only [Interval.times, runLo, runHi, Std.bind_ok]
    exact runOutward
  · change TranscendentalIntervalKernelMath.NI.mk (V r.lo) (V r.hi) = _
    rw [rLo, rHi, loValue, roundValue]
    rfl

#print axioms wide_product_correct
#print axioms grid_prefix_correct
#print axioms discard_nonzero
#print axioms endpoint_correct
#print axioms outward_correct
#print axioms times

end Feelite.TranscendentalIntervalTimes
