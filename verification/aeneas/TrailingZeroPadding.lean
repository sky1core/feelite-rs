import TrailingZeroScalar

namespace Feelite.DecimalNormalization
set_option linter.concreteInstances false
variable [DecimalNormalizeExtract.ExternalFunctions]
open Aeneas Aeneas.Std Result
open Feelite.DivisionCorePremises Feelite.DivisionProof Feelite.DivisionSpec
#print axioms coefficient_copy
end Feelite.DecimalNormalization

namespace Feelite.TrailingZeros

open Aeneas Aeneas.Std
open Feelite.DecimalNormalization Feelite.DivisionCorePremises Feelite.DivisionProof Feelite.DivisionSpec
open DecimalNormalizeExtract.decimal_factors

set_option linter.concreteInstances false
variable [DecimalNormalizeExtract.ExternalFunctions]

omit [DecimalNormalizeExtract.ExternalFunctions] in
theorem scalar_words (x : U128) :
    ∃ hi : U128, (x >>> 64#i32 : Result U128) = .ok hi ∧
      coefficientValue (Array.make 4#usize
        [UScalar.cast .U64 x, UScalar.cast .U64 hi, 0#u64, 0#u64]) = x.val := by
  obtain ⟨hi, run, hiVal, _⟩ := checked (U128.ShiftRight_IScalar_spec x 64#i32 (by decide) (by decide))
  change hi.val = x.val >>> 64 at hiVal
  rw [Nat.shiftRight_eq_div_pow] at hiVal
  have hiFits : hi.val < 2 ^ 64 := by
    rw [hiVal, Nat.div_lt_iff_lt_mul (by decide)]
    exact x.hBounds
  refine ⟨hi, run, ?_⟩
  change x.val % 2 ^ 64 + 2 ^ 64 * (hi.val % 2 ^ 64 + 2 ^ 64 * (0 + 2 ^ 64 * (0 + 2 ^ 64 * 0))) = x.val
  rw [Nat.mod_eq_of_lt hiFits, hiVal]
  simpa only [Nat.mul_zero, Nat.add_zero] using Nat.mod_add_div x.val (2 ^ 64)

omit [DecimalNormalizeExtract.ExternalFunctions] in
theorem packed_value (low high : U64) :
    ∃ n, DecimalNormalizeExtract.decimal_limb.coefficient_u128 low high = .ok n ∧
      n.val = low.val + 2 ^ 64 * high.val := by
  let hi := core.convert.num.FromU128U64.from high
  let lo := core.convert.num.FromU128U64.from low
  have hiVal : hi.val = high.val := core.convert.num.FromU128U64.from_val_eq high
  have loVal : lo.val = low.val := core.convert.num.FromU128U64.from_val_eq low
  let placed : U128 := ⟨hi.bv <<< 64⟩
  have shift : (hi <<< (64#i32) : Result U128) = .ok placed := by
    change UScalar.shiftLeft_IScalar hi (64#i32) = _
    unfold UScalar.shiftLeft_IScalar UScalar.shiftLeft
    have shiftVal : (64#i32).val = 64 := by rw [IScalar.ofInt_val_eq]
    have shiftNat : (64#i32).toNat = 64 := by rw [IScalar.toNat, shiftVal]; rfl
    rw [shiftNat, ite_eq_left (show 64 < UScalarTy.U128.numBits by decide),
      ite_eq_left (show 0 ≤ (64#i32).val by rw [shiftVal]; omega)]
    rfl
  have small := U64.lt_succ_max high
  have lowSmall := U64.lt_succ_max low
  have shifted : placed.val = high.val * 2 ^ 64 := by
    change (hi.bv <<< (64 : Nat)).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show hi.bv.toNat = hi.val from rfl, hiVal]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨placed ||| lo, ?_, ?_⟩
  · simp only [DecimalNormalizeExtract.decimal_limb.coefficient_u128, Std.lift, Std.bind_ok,
      ← show hi = core.convert.num.FromU128U64.from high from rfl, shift]
    rfl
  · change (placed.bv ||| lo.bv).toNat = _
    rw [BitVec.toNat_or]
    change placed.val ||| lo.val = _
    rw [shifted, loVal, ← Nat.shiftLeft_eq,
      ← Nat.shiftLeft_add_eq_or_of_lt (i := 64) lowSmall, Nat.shiftLeft_eq]
    omega

theorem remove_decimal_padding_correct {W : Nat} (wide : 4 ≤ W) (contracts : OuterContractsFor W) :
    DecimalPadding.RemovesZeros DivisionSpec.coefficientValue
      DecimalNormalizeExtract.decimal_factors.Uint256.remove_decimal_padding := by
  intro a limit
  obtain ⟨low, high, upper, top, shape⟩ := List.length_eq_four.mp a.property
  unfold Uint256.remove_decimal_padding
  simp only [Array.index_usize, Array.getElem?_Usize_eq, shape,
    show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
    show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Std.bind_ok, Std.lift]
  by_cases narrow : upper ||| top = 0#u64
  · rw [ite_eq_left narrow]
    have zero : upper.val = 0 ∧ top.val = 0 := by
      have h : (upper ||| top).val = 0 := congrArg UScalar.val narrow
      rwa [UScalar.val_or, Nat.or_eq_zero_iff] at h
    obtain ⟨x, packRun, packVal⟩ := packed_value low high
    have aVal : coefficientValue a = x.val := by
      rw [packVal]
      unfold coefficientValue
      rw [shape]
      change low.val + 2 ^ 64 * (high.val + 2 ^ 64 * (upper.val + 2 ^ 64 * (top.val + 2 ^ 64 * 0))) = _
      rw [zero.1, zero.2]
      simp
    obtain ⟨out, count, run, bound, small, value, wasZero, stopped⟩ := strip_u128_correct contracts.tz x limit
    obtain ⟨hi, shiftRun, outVal⟩ := scalar_words out
    refine ⟨Array.make 4#usize [UScalar.cast .U64 out, UScalar.cast .U64 hi, 0#u64, 0#u64],
      count, ?_, bound, small, ?_, ?_, ?_⟩
    · simp only [packRun, run, shiftRun, Std.bind_ok, Std.uncurry_apply_pair]
    · rw [aVal, outVal]
      exact value
    · simpa only [aVal] using wasZero
    · simpa only [aVal, outVal] using stopped
  rw [ite_eq_right narrow]
  have alen : a.to_slice.val.length = 4 := Array.length_to_slice a
  obtain ⟨used, trimRun, trim⟩ := contracts.trim a.to_slice (alen.trans_le wide)
  obtain ⟨words, restore, indexed⟩ := mutPrefix a.to_slice used trim.1
  have indexRun :
      core.array.Array.index_mut (core.ops.index.IndexMutSlice WordSliceIndex)
        a { «end» := used } = .ok (words, fun w => a.from_slice (restore w)) := by
    unfold core.array.Array.index_mut
    change (do
      let (s, b) ← (core.ops.index.IndexMutSlice WordSliceIndex).index_mut a.to_slice { «end» := used }
      pure (s, fun v => a.from_slice (b v))) = _
    have run : (core.ops.index.IndexMutSlice WordSliceIndex).index_mut a.to_slice { «end» := used } =
        .ok (words, restore) := indexed.run
    rw [run, Std.bind_tc_ok]
    rfl
  have wlen : words.val.length ≤ 4 := indexed.length.trans_le (alen ▸ trim.1)
  have wtrim : NonzeroEnd words.val := by rw [indexed.val]; exact trim.2.2
  have wval : wordsValue words.val = coefficientValue a := by
    rw [indexed.val, trim.value, Array.val_to_slice, coefficient_words]
  let scratch := (Array.repeat 4#usize 0#u64).to_slice
  have room : words.val.length ≤ scratch.val.length := by
    rw [show scratch.val.length = 4 from Array.length_to_slice _]
    exact wlen
  let cap := UScalar.hcast .I128 limit
  have capVal : cap.val = (limit.val : Int) := by
    rw [UScalar.hcast_val_eq]
    change Int.bmod (limit.val : Int) (2 ^ 128) = _
    have h := U64.lt_succ_max limit
    change limit.val < 2 ^ 64 at h
    apply Int.bmod_eq_of_le_mul_two <;> omega
  obtain ⟨out, count, back, run, stripped, short, _⟩ :=
    strip_decimal_trailing_zeros_correct contracts words scratch cap wtrim (wlen.trans wide) room
  have bound : count.val ≤ (limit.val : Int) := by
    have h := stripped.bound
    rw [capVal, max_eq_left (by omega)] at h
    exact h
  have countZero (zero : coefficientValue a = 0) : count.val = 0 := by
    have empty : words.val = [] := by
      by_contra! nonempty
      have pos := value_pos_of_nonempty nonempty wtrim
      omega
    rw [strip_empty words scratch cap empty] at run
    exact congrArg (fun v : (Slice U64 × I128) × (Slice U64 × Slice U64) => v.1.2.val)
      (Result.ok_injective run).symm
  have countSmall : count.val.toNat ≤ 77 := by
    by_cases zero : coefficientValue a = 0
    · simp [countZero zero]
    · have h := stripped.value
      rw [wval] at h
      have pos : 0 < wordsValue out.val := by
        by_contra! hz
        have eq : wordsValue out.val = 0 := Nat.eq_zero_of_le_zero hz
        simp [eq, zero] at h
      by_contra! large
      have lower := Nat.pow_le_pow_right (by decide : 0 < 10) (show 78 ≤ count.val.toNat by omega)
      have product := Nat.le_mul_of_pos_left (10 ^ count.val.toNat) pos
      have fits := coefficientValue_lt a
      unfold capacity at fits
      have tooLarge : (2 : Nat) ^ 256 ≤ 10 ^ 78 := by decide
      omega
  have castVal : (IScalar.hcast .U32 count).val = count.val.toNat := by
    rw [IScalar.hcast_val_eq]
    change (count.val % (2 ^ 32)).toNat = count.val.toNat
    rw [Int.emod_eq_of_lt stripped.nonneg (by omega)]
  obtain ⟨pre, copyBack, index, copy, outVal⟩ := coefficient_copy_value out (short.trans wlen)
  refine ⟨copyBack out, IScalar.hcast .U32 count, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Std.bind_ok, trimRun, indexRun, Std.uncurry_apply_pair, Array.to_slice_mut,
      DecimalNormalizeExtract.I128.Insts.CoreConvertFromU64.from, ← show cap = UScalar.hcast .I128 limit from rfl,
      ← show scratch = (Array.repeat 4#usize 0#u64).to_slice from rfl, run, DecimalNormalizeExtract.payload.read_uint256, index, copy]
  · rw [castVal]; omega
  · rwa [castVal]
  · rw [castVal, outVal, ← wval]
    exact stripped.value
  · intro zero
    simp [castVal, countZero zero]
  · intro nonzero below
    rw [castVal] at below
    rw [outVal]
    rcases stripped.stopped with capHit | empty | reduced
    · rw [capVal, max_eq_left (by omega)] at capHit
      omega
    · have hv := stripped.value
      rw [wval, empty, words_nil, Nat.zero_mul] at hv
      exact (nonzero hv).elim
    · exact reduced

#print axioms remove_decimal_padding_correct
end Feelite.TrailingZeros
