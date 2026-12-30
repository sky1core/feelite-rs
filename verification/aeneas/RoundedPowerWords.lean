import DivisionCarry
import DivisionQuantumPrimitiveContracts
import DivisionLimbQuotientNarrow
import PowerStageProbe

/-!
The 256-bit operations of `rounded_power::Bound::quantize` and `reciprocal_endpoint` on the
extracted word functions: `append_bounded`, the increment by one, and the magnitude comparison.
-/

namespace Feelite.RoundedPowerWords

open Aeneas Aeneas.Std Result
open Feelite.DivisionSpec Feelite.DivisionCorePremises Feelite.DivisionProof
open Feelite.QuantumPrimitiveContracts (CarryMulAdd CombineAddPremise add_with_status_correct)
open feelite_decnum

/-- `Uint256([1, 0, 0, 0])`. -/
def one : Uint256 := Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64]

theorem append_bounded_spec (mul : CarryMulAdd) (value : Uint256) (digit : U8)
    (h : coefficientValue value * 10 + digit.val < capacity) :
    ∃ out, rounded_power.append_bounded value digit = .ok out ∧
      coefficientValue out = coefficientValue value * 10 + digit.val := by
  obtain ⟨carry, out, run, len, val⟩ :=
    multiply_add_correct mul (Array.to_slice value) 10#u64 (core.convert.num.FromU64U8.from digit)
  have hl := uint256_slice_length value
  rw [hl] at len val
  rw [slice_array_val, ← coefficient_words] at val
  have hd := core.convert.num.FromU64U8.from_val_eq digit
  have ten : (10#u64).val = 10 := rfl
  rw [hd, ten] at val
  have cap : radix ^ 4 = capacity := by
    unfold radix capacity
    norm_num
  rw [cap] at val
  have cz : carry.val = 0 := by
    by_contra hne
    have : capacity ≤ carry.val * capacity := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
    omega
  refine ⟨Array.from_slice value out, ?_, ?_⟩
  · simp only [rounded_power.append_bounded, Array.to_slice_mut, Std.lift, Std.bind_ok,
      Std.uncurry_apply_pair, run]
  · rw [coefficient_words, Array.from_slice_val _ _ len]
    rw [cz] at val
    omega

theorem zero_value : coefficientValue rounded_power.ZERO = 0 := by
  simp [coefficientValue, rounded_power.ZERO]

theorem one_value : coefficientValue one = 1 := by
  simp [coefficientValue, one, Array.make_val]

theorem increment_spec (add : CombineAddPremise radix_carry.combine_equal_width.byOp) (a : Uint256)
    (h : coefficientValue a + 1 < capacity) :
    ∃ out fits, Uint256.add_with_status a one = .ok (out, fits) ∧
      coefficientValue out = coefficientValue a + 1 := by
  obtain ⟨out, carry, run, hf, hv⟩ := add_with_status_correct add a one
  rw [one_value] at hf hv
  have noCarry : carry = false := by
    cases carry <;> simp [h] at hf ⊢
  refine ⟨out, !carry, ?_, hv noCarry⟩
  simp [Uint256.add_with_status, run, Std.bind_ok, Std.uncurry_apply_pair, noCarry]

theorem compare_words (c : DivisionLimbQuotientNarrow.IterCmpPremise) (a b : Slice U64)
    (ha : a.val.length = 4) (hb : b.val.length = 4) :
    payload.compare_equal_width core.cmp.OrdU64 a b =
      .ok (compare (wordsValue a.val) (wordsValue b.val)) := by
  unfold payload.compare_equal_width
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default, Std.bind_ok]
  exact c ⟨a, 0⟩ ⟨b, 0⟩ rfl rfl ha hb

theorem cmp_mag_spec (c : DivisionLimbQuotientNarrow.IterCmpPremise) (a b : Uint256) :
    ∃ o, Uint256.cmp_mag a b = .ok o ∧
      (o.val < 0 ↔ coefficientValue a < coefficientValue b) := by
  unfold Uint256.cmp_mag
  simp only [Std.lift, Std.bind_ok,
    compare_words c _ _ (uint256_slice_length a) (uint256_slice_length b),
    slice_array_val, ← coefficient_words]
  change ∃ o, (match compare (coefficientValue a) (coefficientValue b) with
    | .lt => ok (-1)#i8 | .eq => ok 0#i8 | .gt => ok 1#i8) = .ok o ∧ _
  generalize heq : compare (coefficientValue a) (coefficientValue b) = ord
  cases ord with
  | lt => exact ⟨_, rfl, by simp [Nat.compare_eq_lt.mp heq]⟩
  | eq => exact ⟨_, rfl, by simp [Nat.compare_eq_eq.mp heq]⟩
  | gt => exact ⟨_, rfl, by simp [(Nat.compare_eq_gt.mp heq).not_gt]⟩

end Feelite.RoundedPowerWords
