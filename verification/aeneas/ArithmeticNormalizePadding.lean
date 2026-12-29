import ArithmeticWordSearch
import NormalizeArithmeticContract
import ExactDecimalArithmeticAssembly
import ExactArithmeticScale
import ExactArithmeticStd
import NormalizeDivisionReference.NormalizeWordDivision
import NormalizeDivisionReference.NormalizeWordSearch
import NormalizeDivisionReference.TrailingZeroPadding
import NormalizeExtractedBridge
import WordDivisionTraversal

namespace Feelite.ArithmeticNormalizePadding

open Aeneas Aeneas.Std
open Feelite.DecimalNormalization (TrailingZerosContract OuterContractsFor U32ToI128Contract
  trim_contract_of_search NonzeroEnd prefixSlice mutPrefix)
open Feelite.NormalizeArithmeticContract (storedMagnitude storedWidth StripObservation)
open Feelite.NormalizeExtractedBridge (exactPrimitives removeDecimalPaddingSame)

theorem paddingHoldsWithWiden
    (widen : ExactDecimalArithmeticPremises.FromU32Premise feelite_decnum.I128.Insts.CoreConvertFromU32.from)
    (trailing : @TrailingZerosContract exactPrimitives)
    (search : _root_.Feelite.SliceSearch.LastIndex ArithmeticWordSearch.find) :
    DecimalPadding.RemovesZeros ExactDecimalArithmeticSpec.coefficientValue
      feelite_decnum.decimal_factors.Uint256.remove_decimal_padding := by
  let _ : DecimalNormalizeExtract.ExternalFunctions := exactPrimitives
  have indexSearch : _root_.Feelite.SliceSearch.LastIndex (@NormalizeWordSearch.find exactPrimitives) := search
  have outer : @OuterContractsFor exactPrimitives 4 :=
    ⟨trailing, widen,
      WordDivisionModel.separate_of_traversal 4 rfl,
      WordDivisionModel.normalizationWidth_of_correspondence 4 _root_.Feelite.WordDivisionTraversal.agrees,
      trim_contract_of_search (NormalizeWordSearch.premiseFor indexSearch 4) ⟨rfl, fun _ _ => rfl⟩⟩
  intro a limit
  rw [← removeDecimalPaddingSame]
  exact TrailingZeros.remove_decimal_padding_correct le_rfl outer a limit

theorem stripWordHolds :
    DivisionCorePremises.ScalarPaddingPremise (fun n : U64 => n.val)
      feelite_decnum.decimal_factors.strip_u64_trailing_zeros := by
  have same : NormalizeDivisionReference.feelite_decnum.decimal_factors.strip_u64_trailing_zeros =
      feelite_decnum.decimal_factors.strip_u64_trailing_zeros := by
    with_unfolding_all rfl
  rw [← same]
  exact TrailingZeros.strip_u64_correct

theorem stripDoubleWordHolds (trailing : @TrailingZerosContract exactPrimitives) :
    DivisionCorePremises.ScalarPaddingPremise (fun n : U128 => n.val)
      feelite_decnum.decimal_factors.strip_u128_trailing_zeros := by
  have same : @DecimalNormalizeExtract.decimal_factors.strip_u128_trailing_zeros exactPrimitives =
      feelite_decnum.decimal_factors.strip_u128_trailing_zeros := by
    with_unfolding_all rfl
  rw [← same]
  exact @TrailingZeros.strip_u128_correct exactPrimitives trailing

open Result
open ExactDecimalArithmeticSpec ExactDecimalArithmeticPremises
open ExactDecimalArithmeticProof (checked words_cons words_nil read_uint256_correct small_power10_correct)
open ExactDecimalArithmeticCanonical.Words (radix wordsValue)
open feelite_decnum fixed_exact.normalized

theorem from_wide_correct (c : Uint256) :
    ∃ out, StoredCoefficient.from_wide c = .ok out ∧
      storedMagnitude out = coefficientValue c ∧ storedWidth out := by
  obtain ⟨low, high, a, b, shape⟩ := List.length_eq_four.mp c.property
  have mag : coefficientValue c =
      low.val + 2 ^ 64 * (high.val + 2 ^ 64 * (a.val + 2 ^ 64 * (b.val + 2 ^ 64 * 0))) := by
    unfold coefficientValue
    rw [shape]
    rfl
  have large (h : a ≠ 0#u64 ∨ b ≠ 0#u64) : 2 ^ 128 ≤ coefficientValue c := by
    have pos (x : U64) (hx : x ≠ 0#u64) : 0 < x.val :=
      Nat.pos_of_ne_zero (fun h => hx (UScalar.eq_of_val_eq h))
    rw [mag]
    rcases h with h | h
    · have := pos a h
      omega
    · have := pos b h
      omega
  simp only [StoredCoefficient.from_wide, Array.index_usize, Array.getElem?_Usize_eq, shape,
    show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
    show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Std.bind_ok]
  split
  · split
    · obtain ⟨n, run, val⟩ := Feelite.TrailingZeros.packed_value low high
      change decimal_limb.coefficient_u128 low high = _ at run
      refine ⟨.Narrow n, by simp only [run, Std.bind_ok], ?_, trivial⟩
      change n.val = coefficientValue c
      rw [mag, val]
      change low.val + 2 ^ 64 * high.val =
        low.val + 2 ^ 64 * (high.val + 2 ^ 64 * (0 + 2 ^ 64 * (0 + 2 ^ 64 * 0)))
      ring
    · exact ⟨.Wide c, rfl, rfl, large (Or.inr (by assumption))⟩
  · exact ⟨.Wide c, rfl, rfl, large (Or.inl (by assumption))⟩

theorem trimmed_lower {xs : List U64} (trim : NonzeroEnd xs) (nonempty : xs ≠ []) :
    radix ^ (xs.length - 1) ≤ wordsValue xs := by
  induction xs with
  | nil => contradiction
  | cons first xs ih =>
    cases xs with
    | nil =>
      have pos := Nat.pos_of_ne_zero (trim first (by simp))
      simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel, pow_zero, words_cons,
        words_nil, Nat.mul_zero, Nat.add_zero]
      omega
    | cons second rest =>
      have tail : NonzeroEnd (second :: rest) := by
        intro last h
        exact trim last (by simpa using h)
      have bound := Nat.mul_le_mul_left radix (ih tail (by simp))
      rw [words_cons]
      have step : (List.length (first :: second :: rest) - 1) =
          (List.length (second :: rest) - 1) + 1 := by simp
      rw [step, pow_succ']
      exact bound.trans (Nat.le_add_left _ _)

theorem from_words_correct (words : Slice U64) (trim : NonzeroEnd words.val) :
    ∃ r, StoredCoefficient.from_words words = .ok r ∧
      match r with
      | .Ok v => storedMagnitude v = wordsValue words.val ∧ storedWidth v
      | .Err .Unrepresentable => 2 ^ 256 ≤ wordsValue words.val := by
  have len : (Slice.len words).val = words.val.length := rfl
  have large {n : Nat} (lower : n + 1 ≤ words.val.length) :
      radix ^ n ≤ wordsValue words.val := by
    have nonempty : words.val ≠ [] := by intro empty; simp [empty] at lower
    exact (Nat.pow_le_pow_right (by decide : 0 < radix) (by omega)).trans (trimmed_lower trim nonempty)
  have wide (n : Nat) (length : words.val.length = n) (lo : 3 ≤ n) (hi : n ≤ 4) :
      ∃ out, payload.read_uint256 words = .ok out ∧
        storedMagnitude (.Wide out) = wordsValue words.val ∧ storedWidth (.Wide out) := by
    obtain ⟨out, run, mag⟩ := read_uint256_correct words (length ▸ hi)
    refine ⟨out, run, mag, ?_⟩
    change 2 ^ 128 ≤ coefficientValue out
    rw [mag]
    exact large (n := 2) (by omega)
  unfold StoredCoefficient.from_words
  simp only [len]
  split
  · rename_i empty
    have nil : words.val = [] := List.length_eq_zero_iff.mp empty
    exact ⟨.Ok (.Narrow 0#u128), rfl, by simp only [storedMagnitude, nil, words_nil]; rfl, trivial⟩
  · rename_i length
    have short := List.length_eq_one_iff.mp length
    obtain ⟨low, shape⟩ := short
    refine ⟨.Ok (.Narrow (core.convert.num.FromU128U64.from low)), ?_, ?_, trivial⟩
    · simp only [Slice.index_usize, Slice.getElem?_Usize_eq, shape,
        show (0#usize).val = 0 from rfl, List.getElem?_cons_zero, Std.lift, Std.bind_ok]
    · rw [shape]
      change (core.convert.num.FromU128U64.from low).val = _
      rw [core.convert.num.FromU128U64.from_val_eq, words_cons, words_nil, mul_zero, add_zero]
  · rename_i length
    obtain ⟨low, high, shape⟩ := List.length_eq_two.mp length
    obtain ⟨n, run, mag⟩ := Feelite.TrailingZeros.packed_value low high
    change decimal_limb.coefficient_u128 low high = _ at run
    refine ⟨.Ok (.Narrow n), ?_, ?_, trivial⟩
    · simp only [Slice.index_usize, Slice.getElem?_Usize_eq, shape,
        show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Std.bind_ok, run]
    · change n.val = wordsValue words.val
      rw [mag, shape, words_cons, words_cons, words_nil]
      rfl
  · rename_i length
    obtain ⟨out, run, value, width⟩ := wide 3 length (by decide) (by decide)
    exact ⟨.Ok (.Wide out), by simp only [run, Std.bind_ok], value, width⟩
  · rename_i length
    obtain ⟨out, run, value, width⟩ := wide 4 length (by decide) (by decide)
    exact ⟨.Ok (.Wide out), by simp only [run, Std.bind_ok], value, width⟩
  · refine ⟨.Err .Unrepresentable, rfl, ?_⟩
    apply large (n := 4)
    by_contra! short
    have cases : words.val.length = 0 ∨ words.val.length = 1 ∨ words.val.length = 2 ∨
        words.val.length = 3 ∨ words.val.length = 4 := by omega
    rcases cases with a | a | a | a | a <;> contradiction

theorem pad_wide_correct
    (mul : CarryingMulAddPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise feelite_decnum.core.slice.Slice.first_mut)
    (c : Uint256) (places : U64) :
    ∃ r, StoredCoefficient.pad_wide c places = .ok r ∧
      match r with
      | .Ok v => storedMagnitude v = coefficientValue c * 10 ^ places.val ∧ storedWidth v
      | .Err .Unrepresentable => 2 ^ 256 ≤ coefficientValue c * 10 ^ places.val := by
  obtain ⟨scaled, fits, run, fitsIff, mag, _⟩ := ExactArithmeticOperandScale.scale_correct mul first c places
  cases fits with
  | false =>
    simp only [Bool.false_eq_true, false_iff] at fitsIff
    exact ⟨.Err .Unrepresentable, by
      simp only [StoredCoefficient.pad_wide,
        run, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte],
      Nat.le_of_not_gt fitsIff⟩
  | true =>
    obtain ⟨out, store, value, width⟩ := from_wide_correct scaled
    refine ⟨.Ok out, ?_, value.trans (mag rfl), width⟩
    simp only [StoredCoefficient.pad_wide,
      run, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte, store]

private theorem scalar_width {w : Nat} (x : BitVec w) (bits : U32)
    (bitsVal : bits.val = w) (small : w < 2 ^ 32) :
    ∃ width, (bits - (⟨(BitVec.leadingZeros x : BitVec 32)⟩ : U32) : Result U32) = .ok width ∧
      width.val ≤ w ∧ x.toNat < 2 ^ width.val := by
  let zeros := (⟨(BitVec.leadingZeros x : BitVec 32)⟩ : U32)
  have lead : BitVec.leadingZeros x = if x.toNat = 0 then w else w - (x.toNat.log2 + 1) := by
    unfold BitVec.leadingZeros
    rw [← Nat.log2_eq_log_two]
    have zero : x = 0 ↔ x.toNat = 0 := BitVec.toNat_inj.symm
    by_cases h : x.toNat = 0
    · rw [ite_eq_left h, ite_eq_left (zero.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (mt zero.mp h)]
      omega
  have zerosVal : zeros.val = BitVec.leadingZeros x := by
    change (BitVec.ofNat 32 (BitVec.leadingZeros x)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    rw [lead]
    split <;> omega
  have zerosBound : zeros.val ≤ bits.val := by
    rw [zerosVal, bitsVal, lead]
    split <;> omega
  obtain ⟨width, run, val, _⟩ := checked (U32.sub_spec (x := bits) (y := zeros) zerosBound)
  refine ⟨width, run, by omega, ?_⟩
  rw [val, bitsVal, zerosVal, lead]
  by_cases pos : x.toNat = 0
  · simp [pos]
  · rw [ite_eq_right pos]
    have log := (Nat.log2_lt pos).mpr x.isLt
    rw [show w - (w - (x.toNat.log2 + 1)) = x.toNat.log2 + 1 by omega]
    exact (Nat.log2_lt pos).mp (Nat.lt_succ_self _)

private theorem scalar_pad {ty : UScalarTy} (self : UScalar ty) (places : U64)
    (limit : U64) (limitVal : limit.val ≤ 38)
    (bits : U32) (bitsVal : bits.val = ty.numBits) (bound : ty.numBits ≤ 128)
    (bitLen : Result U32)
    (bitCorrect : ∃ width, bitLen = .ok width ∧ width.val ≤ ty.numBits ∧ self.val < 2 ^ width.val)
    (scale : U32 → Result (UScalar ty))
    (scaleCorrect : ∀ k, k.val ≤ limit.val → self.val * 10 ^ k.val < 2 ^ ty.numBits →
      ∃ out, scale k = .ok out ∧ out.val = self.val * 10 ^ k.val)
    (store : UScalar ty → Result StoredCoefficient)
    (storeCorrect : ∀ x, ∃ v, store x = .ok v ∧ storedMagnitude v = x.val ∧ storedWidth v)
    (wide : Result (core.result.Result StoredCoefficient FixedExactError))
    (wideCorrect : ∃ r, wide = .ok r ∧
      match r with
      | .Ok v => storedMagnitude v = self.val * 10 ^ places.val ∧ storedWidth v
      | .Err .Unrepresentable => 2 ^ 256 ≤ self.val * 10 ^ places.val) :
    ∃ r, (do
      if places ≤ limit then
        let width ← bitLen
        let table ← decimal_limb.POWER10_BITS
        let powerWidth ← table.index_usize (UScalar.cast .Usize places)
        let combined ← width + powerWidth
        if combined ≤ bits then
          let x ← scale (UScalar.cast .U32 places)
          let v ← store x
          ok (core.result.Result.Ok v)
        else wide
      else wide) = .ok r ∧
      match r with
      | .Ok v => storedMagnitude v = self.val * 10 ^ places.val ∧ storedWidth v
      | .Err .Unrepresentable => 2 ^ 256 ≤ self.val * 10 ^ places.val := by
  by_cases within : places ≤ limit
  · have placesBound : places.val ≤ limit.val := within
    obtain ⟨width, widthRun, widthBound, selfFit⟩ := bitCorrect
    obtain ⟨table, tableRun, widths⟩ := Feelite.ExactDecimalArithmeticProof.powerBitTable
    let i := UScalar.cast .Usize places
    let k := UScalar.cast .U32 places
    have kVal : k.val = places.val := by
      change places.val % 2 ^ 32 = _
      exact Nat.mod_eq_of_lt (by omega)
    have iVal : i.val = places.val := by
      change (UScalar.cast .Usize places).val = _
      rw [UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      have ptr : 32 ≤ UScalarTy.Usize.numBits := by
        change 32 ≤ System.Platform.numBits
        rcases System.Platform.numBits_eq with h | h <;> omega
      exact (show places.val < 2 ^ 32 by omega).trans_le (Nat.pow_le_pow_right (by decide) ptr)
    have valid : i.val < 78 := by omega
    obtain ⟨powerWidth, indexed, entry⟩ := checked
      (Array.index_usize_spec table i (by change i.val < table.val.length; rwa [table.property]))
    obtain ⟨powerFit, powerBound⟩ := widths i.val valid
    rw [← entry, iVal] at powerFit
    rw [← entry] at powerBound
    obtain ⟨combined, added, sum⟩ := checked (U32.add_spec (x := width) (y := powerWidth) (by scalar_tac))
    simp only [Std.bind_tc_eq, within, ↓reduceIte, widthRun, tableRun, Std.bind_ok,
      ← show i = UScalar.cast .Usize places from rfl, indexed, added,
      ← show k = UScalar.cast .U32 places from rfl]
    by_cases fits : combined ≤ bits
    · rw [ite_eq_left fits]
      have accepted : combined.val ≤ bits.val := fits
      have product := Nat.mul_lt_mul_of_lt_of_le selfFit powerFit.le (Nat.pow_pos (by decide))
      rw [← pow_add, ← sum] at product
      have range : self.val * 10 ^ k.val < 2 ^ ty.numBits := by
        rw [kVal]
        exact product.trans_le (Nat.pow_le_pow_right (by decide) (bitsVal ▸ accepted))
      obtain ⟨out, scaled, outVal⟩ := scaleCorrect k (by omega) range
      obtain ⟨v, stored, mag, canonical⟩ := storeCorrect out
      exact ⟨.Ok v, by simp only [scaled, stored, Std.bind_ok], by rw [mag, outVal, kVal], canonical⟩
    · simpa only [ite_eq_right fits] using wideCorrect
  · simpa only [ite_eq_right within] using wideCorrect

private theorem wide_from_scalar (x : U128) (places : U64)
    (mul : CarryingMulAddPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise feelite_decnum.core.slice.Slice.first_mut) :
    ∃ r, (do
      let hi ← x >>> 64#i32
      StoredCoefficient.pad_wide (Array.make 4#usize [UScalar.cast .U64 x,
        UScalar.cast .U64 hi, 0#u64, 0#u64]) places) = .ok r ∧
      match r with
      | .Ok v => storedMagnitude v = x.val * 10 ^ places.val ∧ storedWidth v
      | .Err .Unrepresentable => 2 ^ 256 ≤ x.val * 10 ^ places.val := by
  obtain ⟨hi, shift, val⟩ := Feelite.TrailingZeros.scalar_words x
  obtain ⟨r, run, correct⟩ := pad_wide_correct mul first
    (Array.make 4#usize [UScalar.cast .U64 x, UScalar.cast .U64 hi, 0#u64, 0#u64]) places
  change coefficientValue (Array.make 4#usize
    [UScalar.cast .U64 x, UScalar.cast .U64 hi, 0#u64, 0#u64]) = x.val at val
  rw [val] at correct
  exact ⟨r, by simp only [Std.bind_tc_eq, shift, Std.bind_ok, run], correct⟩

set_option maxHeartbeats 800000 in
theorem pad64_correct
    (mul : CarryingMulAddPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise feelite_decnum.core.slice.Slice.first_mut)
    (c places : U64) :
    ∃ r, U64.Insts.Feelite_decnumFixed_exactNormalizedNormalization.pad c places = .ok r ∧
      match r with
      | .Ok v => storedMagnitude v = c.val * 10 ^ places.val ∧ storedWidth v
      | .Err .Unrepresentable => 2 ^ 256 ≤ c.val * 10 ^ places.val := by
  convert scalar_pad c places 19#u64 (by decide) core.num.U64.BITS rfl (by decide)
    (U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.bit_len c) ?_
    (U64.Insts.Feelite_decnumFixed_exactNormalizedWorkspace.scale c) ?_
    U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.stored ?_
    (do
      let w ← U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.into_wide c
      StoredCoefficient.pad_wide w places) ?_ using 1
  · simp only [U64.Insts.Feelite_decnumFixed_exactNormalizedNormalization.pad,
      Std.bind_tc_eq, Std.lift, Std.bind_ok]
  · simpa only [U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.bit_len,
      core.num.U64.leading_zeros, UScalarTy.U64_numBits_eq, UScalar.val, Std.lift, Std.bind_ok] using scalar_width c.bv core.num.U64.BITS rfl (by decide)
  · intro k bound fit
    obtain ⟨factor, factorRun, factorVal⟩ := Feelite.ExactDecimalArithmeticProof.small_power10_correct k bound
    obtain ⟨out, run, val⟩ := checked (U64.mul_spec (x := c) (y := factor) (by scalar_tac))
    exact ⟨out, by simp only [U64.Insts.Feelite_decnumFixed_exactNormalizedWorkspace.scale,
      factorRun, Std.bind_ok, run], by rwa [← factorVal]⟩
  · intro x
    exact ⟨.Narrow (core.convert.num.FromU128U64.from x), by
      simp only [U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.stored, Std.lift, Std.bind_ok],
      core.convert.num.FromU128U64.from_val_eq _, trivial⟩
  · simpa only [U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.into_wide,
      core.convert.num.FromU128U64.from_val_eq, Std.bind_tc_eq, Std.lift, Std.bind_ok,
      Std.bind_assoc] using
      wide_from_scalar (core.convert.num.FromU128U64.from c) places mul first

set_option maxHeartbeats 800000 in
theorem pad128_correct
    (mul : CarryingMulAddPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise feelite_decnum.core.slice.Slice.first_mut)
    (c : U128) (places : U64) :
    ∃ r, U128.Insts.Feelite_decnumFixed_exactNormalizedNormalization.pad c places = .ok r ∧
      match r with
      | .Ok v => storedMagnitude v = c.val * 10 ^ places.val ∧ storedWidth v
      | .Err .Unrepresentable => 2 ^ 256 ≤ c.val * 10 ^ places.val := by
  convert scalar_pad c places 38#u64 (by decide) core.num.U128.BITS rfl (by decide)
    (U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.bit_len c) ?_
    (U128.Insts.Feelite_decnumFixed_exactNormalizedWorkspace.scale c) ?_
    U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.stored ?_
    (do
      let w ← U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.into_wide c
      StoredCoefficient.pad_wide w places) ?_ using 1
  · simp only [U128.Insts.Feelite_decnumFixed_exactNormalizedNormalization.pad,
      Std.bind_tc_eq, Std.lift, Std.bind_ok]
  · simpa only [U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.bit_len,
      core.num.U128.leading_zeros, UScalarTy.U128_numBits_eq, UScalar.val, Std.lift, Std.bind_ok] using scalar_width c.bv core.num.U128.BITS rfl (by decide)
  · intro k bound fit
    obtain ⟨factor, factorRun, factorVal⟩ := Feelite.ExactDecimalArithmeticProof.power10_double k bound
    obtain ⟨out, run, val⟩ := checked (U128.mul_spec (x := c) (y := factor) (by scalar_tac))
    exact ⟨out, by simp only [U128.Insts.Feelite_decnumFixed_exactNormalizedWorkspace.scale,
      factorRun, Std.bind_ok, run], by rwa [← factorVal]⟩
  · intro x
    exact ⟨.Narrow x, by
      simp only [U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.stored,
        core.convert.FromSame.from, Std.lift, Std.bind_ok], rfl, trivial⟩
  · simpa only [U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.into_wide,
      core.convert.FromSame.from, Std.bind_tc_eq, Std.lift, Std.bind_ok, Std.bind_assoc] using
      wide_from_scalar c places mul first

theorem scalarLimit (limit : I128) (nonneg : 0 ≤ limit.val) :
    let capped := core.cmp.impls.OrdI128.min limit (UScalar.hcast .I128 core.num.U64.MAX)
    ((IScalar.hcast .U64 capped).val : Int) = min limit.val (2 ^ 64 - 1) := by
  let cap := UScalar.hcast .I128 core.num.U64.MAX
  have capVal : cap.val = 2 ^ 64 - 1 := by decide +kernel
  let capped := core.cmp.impls.OrdI128.min limit cap
  have value : capped.val = min limit.val (2 ^ 64 - 1) := by
    rw [core.cmp.impls.OrdI128.min_val, capVal]
  change ((IScalar.hcast .U64 capped).val : Int) = _
  rw [IScalar.hcast_val_eq]
  change ((capped.val % (2 ^ 64)).toNat : Int) = _
  have lo : 0 ≤ capped.val := by omega
  have hi : capped.val < 2 ^ 64 := by omega
  rw [Int.emod_eq_of_lt lo hi, Int.toNat_of_nonneg lo, value]

private theorem scalarStrip {C : Type}
    (widen : ExactDecimalArithmeticPremises.FromU32Premise feelite_decnum.I128.Insts.CoreConvertFromU32.from)
    (magnitude : C → Nat)
    (strip : C → U64 → Result (C × U32)) (h : DivisionCorePremises.ScalarPaddingPremise magnitude strip)
    (pack : C → U128) (packValue : ∀ x, (pack x).val = magnitude x)
    (c : C) (limit : I128) (nonneg : 0 ≤ limit.val) (positive : 0 < magnitude c) :
    ∃ out removed i,
      strip c (IScalar.hcast .U64 (core.cmp.impls.OrdI128.min limit
        (UScalar.hcast .I128 core.num.U64.MAX))) = .ok (out, removed) ∧
      I128.Insts.CoreConvertFromU32.from removed = .ok i ∧
      StripObservation (magnitude c) limit (.Ok (.Narrow (pack out), i)) := by
  obtain ⟨out, removed, run, bound, small, value, _, stopped⟩ :=
    h c (IScalar.hcast .U64 (core.cmp.impls.OrdI128.min limit
      (UScalar.hcast .I128 core.num.U64.MAX)))
  obtain ⟨i, cast, iVal⟩ := widen removed
  have capped := scalarLimit limit nonneg
  dsimp only at capped
  refine ⟨out, removed, i, run, cast, magnitude out, removed.val, value, ?_, ?_,
    packValue out, iVal, trivial⟩
  · rw [max_eq_left nonneg]
    omega
  · rw [max_eq_left nonneg]
    intro below
    exact stopped positive.ne' (by omega)

theorem strip64_correctWithWiden
    (widen : ExactDecimalArithmeticPremises.FromU32Premise feelite_decnum.I128.Insts.CoreConvertFromU32.from)
    (c : U64) (limit : I128) (nonneg : 0 ≤ limit.val) (positive : 0 < c.val) :
    ∃ r, U64.Insts.Feelite_decnumFixed_exactNormalizedNormalization.strip c limit = .ok r ∧
      StripObservation c.val limit r := by
  obtain ⟨out, removed, i, run, cast, observation⟩ :=
    scalarStrip widen _ _ stripWordHolds _ core.convert.num.FromU128U64.from_val_eq c limit nonneg positive
  refine ⟨_, ?_, observation⟩
  simp only [U64.Insts.Feelite_decnumFixed_exactNormalizedNormalization.strip,
    U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.strip_padding,
    U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.stored,
    feelite_decnum.I128.Insts.CoreConvertFromU64.from, Std.lift,
    run, cast, Std.bind_ok, Std.uncurry_apply_pair]

theorem strip128_correctWithWiden
    (widen : ExactDecimalArithmeticPremises.FromU32Premise feelite_decnum.I128.Insts.CoreConvertFromU32.from)
    (trailing : @TrailingZerosContract exactPrimitives)
    (c : U128) (limit : I128) (nonneg : 0 ≤ limit.val) (positive : 0 < c.val) :
    ∃ r, U128.Insts.Feelite_decnumFixed_exactNormalizedNormalization.strip c limit = .ok r ∧
      StripObservation c.val limit r := by
  obtain ⟨out, removed, i, run, cast, observation⟩ :=
    scalarStrip widen _ _ (stripDoubleWordHolds trailing) id (fun _ => rfl) c limit nonneg positive
  refine ⟨_, ?_, observation⟩
  simp only [U128.Insts.Feelite_decnumFixed_exactNormalizedNormalization.strip,
    U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.strip_padding,
    U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.stored, core.convert.FromSame.from, id,
    feelite_decnum.I128.Insts.CoreConvertFromU64.from, Std.lift,
    run, cast, Std.bind_ok, Std.uncurry_apply_pair]

theorem stripToStored_correct {W : Nat} (outer : @OuterContractsFor exactPrimitives W)
    (words scratch : Slice U64) (limit : I128)
    (trim : NonzeroEnd words.val) (width : words.val.length ≤ W)
    (room : words.val.length ≤ scratch.val.length) (positive : 0 < wordsValue words.val) :
    ∃ r written work, strip_to_stored words scratch limit = .ok (r, written, work) ∧
      StripObservation (wordsValue words.val) limit r := by
  obtain ⟨out, count, ⟨written, work⟩, run, proof, _, _⟩ :=
    @Feelite.TrailingZeros.strip_decimal_trailing_zeros_correct exactPrimitives W outer words scratch limit trim width room
  rw [Feelite.NormalizeExtractedBridge.stripDecimalTrailingZerosSame] at run
  have countVal : (count.val.toNat : Int) = count.val := Int.toNat_of_nonneg proof.nonneg
  have limitBound : (count.val.toNat : Int) ≤ max limit.val 0 := by rw [countVal]; exact proof.bound
  have stop : (count.val.toNat : Int) < max limit.val 0 → wordsValue out.val % 10 ≠ 0 := by
    rw [countVal]
    intro below
    rcases proof.stopped with atCap | empty | reduced
    · omega
    · have relation := proof.value
      rw [empty] at relation
      change wordsValue words.val = 0 * _ at relation
      rw [Nat.zero_mul] at relation
      omega
    · exact reduced
  obtain ⟨r, store, spec⟩ := from_words_correct out proof.trimmed
  unfold strip_to_stored
  simp only [run, Std.bind_ok, Std.uncurry_apply_pair, store, core.result.Result.Insts.CoreOpsTry.branch]
  cases r with
  | Ok v =>
    exact ⟨.Ok (v, count), written, work, by simp only [Std.bind_ok],
      wordsValue out.val, count.val.toNat, proof.value, limitBound,
      stop, spec.1, countVal.symm, spec.2⟩
  | Err err =>
    cases err
    refine ⟨.Err .Unrepresentable, written, work, ?_, wordsValue out.val,
      count.val.toNat, proof.value, limitBound, stop, spec⟩
    simp only [Std.bind_ok, Std.bind_tc_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

private noncomputable abbrev workspaceBuffer :=
  ArrayU648.Insts.Feelite_decnumFixed_exactNormalizedNormalizationBuffer

noncomputable abbrev workspaceNormalizationInst : Normalization ExactDecimalArithmeticPremises.WideNormalization :=
  WideNormalization.Insts.Feelite_decnumFixed_exactNormalizedNormalization workspaceBuffer

private theorem usedFits (c : ExactDecimalArithmeticPremises.WideNormalization) (domain : WorkspaceDomain c) :
    c.used.val ≤ c.words.to_slice.val.length := by
  rw [ExactDecimalArithmeticProof.slice_array_val, Array.length_eq]
  exact domain.1

theorem workspaceZero (c : ExactDecimalArithmeticPremises.WideNormalization) (domain : WorkspaceDomain c) :
    workspaceNormalizationInst.is_zero c = .ok (decide (workspaceMagnitude c = 0)) := by
  obtain ⟨active, shape⟩ := prefixSlice c.words.to_slice c.used (usedFits c domain)
  have activeValues : active.val = c.words.val.take c.used.val := by
    simpa only [ExactDecimalArithmeticProof.slice_array_val] using shape.val
  have mag : wordsValue active.val = workspaceMagnitude c := congrArg wordsValue activeValues
  have trim : NonzeroEnd active.val := activeValues.symm ▸ domain.2
  have equal : c.used = 0#usize ↔ workspaceMagnitude c = 0 := by
    rw [← mag]
    constructor
    · intro empty
      have nil : active.val = [] :=
        List.length_eq_zero_iff.mp (by rw [shape.length, empty]; rfl)
      rw [nil, words_nil]
    · intro zero
      have nil : active.val = [] := by
        by_contra notNil
        exact (Nat.ne_of_gt (Feelite.TrailingZeros.value_pos_of_nonempty notNil trim)) zero
      apply UScalar.eq_of_val_eq
      rw [← shape.length, nil]
      rfl
  change Result.ok (decide (c.used = 0#usize)) = Result.ok (decide (workspaceMagnitude c = 0))
  rw [decide_eq_decide.mpr equal]

theorem workspacePad
    (mul : CarryingMulAddPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise feelite_decnum.core.slice.Slice.first_mut)
    (c : ExactDecimalArithmeticPremises.WideNormalization) (domain : WorkspaceDomain c) (places : U64) :
    ∃ r, workspaceNormalizationInst.pad c places = .ok r ∧
      match r with
      | .Ok v => storedMagnitude v = workspaceMagnitude c * 10 ^ places.val ∧ storedWidth v
      | .Err .Unrepresentable => 2 ^ 256 ≤ workspaceMagnitude c * 10 ^ places.val := by
  obtain ⟨active, shape⟩ := prefixSlice c.words.to_slice c.used (usedFits c domain)
  have activeValues : active.val = c.words.val.take c.used.val := by
    simpa only [ExactDecimalArithmeticProof.slice_array_val] using shape.val
  have mag : wordsValue active.val = workspaceMagnitude c := congrArg wordsValue activeValues
  have trim : NonzeroEnd active.val := activeValues.symm ▸ domain.2
  change ∃ r, WideNormalization.Insts.Feelite_decnumFixed_exactNormalizedNormalization.pad
    workspaceBuffer c places = .ok r ∧ _
  unfold WideNormalization.Insts.Feelite_decnumFixed_exactNormalizedNormalization.pad
  by_cases long : c.used > 4#usize
  · refine ⟨.Err .Unrepresentable, by rw [ite_eq_left long], ?_⟩
    have longVal : 4 < c.used.val := long
    have nonempty : active.val ≠ [] := by
      intro h
      have len := shape.length
      rw [h] at len
      simp at len
      omega
    have width : 4 ≤ active.val.length - 1 := by rw [shape.length]; omega
    rw [← mag]
    have bound := (Nat.pow_le_pow_right (by decide : 0 < radix) width).trans
      (trimmed_lower trim nonempty)
    exact bound.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 10)))
  · have short : active.val.length ≤ 4 := by rw [shape.length]; exact le_of_not_gt long
    obtain ⟨wide, read, value⟩ := read_uint256_correct active short
    obtain ⟨r, run, spec⟩ := pad_wide_correct mul first wide places
    refine ⟨r, ?_, ?_⟩
    · rw [ite_eq_right long]
      conv_lhs =>
        arg 1
        change Result.ok (Array.to_slice_mut c.words)
      simp only [Array.to_slice_mut,
        Std.bind_ok, Std.uncurry_apply_pair, shape.run, read, run]
    · rwa [value, mag] at spec

theorem workspaceStrip (outer : @OuterContractsFor exactPrimitives 8)
    (c : ExactDecimalArithmeticPremises.WideNormalization) (domain : WorkspaceDomain c)
    (limit : I128) (positive : 0 < workspaceMagnitude c) :
    ∃ r, workspaceNormalizationInst.strip c limit = .ok r ∧
      StripObservation (workspaceMagnitude c) limit r := by
  obtain ⟨active, back, shape⟩ := mutPrefix c.words.to_slice c.used (usedFits c domain)
  have activeValues : active.val = c.words.val.take c.used.val := by
    simpa only [ExactDecimalArithmeticProof.slice_array_val] using shape.val
  have mag : wordsValue active.val = workspaceMagnitude c := congrArg wordsValue activeValues
  have trim : NonzeroEnd active.val := activeValues.symm ▸ domain.2
  have width : active.val.length ≤ 8 := shape.length.trans_le domain.1
  have small : c.used ≤ 8#usize := domain.1
  let scratch := (Array.repeat 8#usize 0#u64).to_slice
  have room : active.val.length ≤ scratch.val.length := by
    rw [show scratch = (Array.repeat 8#usize 0#u64).to_slice from rfl,
      ExactDecimalArithmeticProof.slice_array_val, Array.length_eq]
    exact width
  obtain ⟨r, written, work, run, observation⟩ :=
    stripToStored_correct outer active scratch limit trim width room (mag.symm ▸ positive)
  refine ⟨r, ?_, mag ▸ observation⟩
  change WideNormalization.Insts.Feelite_decnumFixed_exactNormalizedNormalization.strip
    workspaceBuffer c limit = .ok r
  unfold WideNormalization.Insts.Feelite_decnumFixed_exactNormalizedNormalization.strip
  conv_lhs =>
    arg 1
    change Result.ok (Array.to_slice_mut c.words)
  simp only [Std.bind_ok, Std.uncurry_apply_pair, shape.run, ite_eq_left small,
    Std.lift, Array.to_slice_mut, ← show scratch = (Array.repeat 8#usize 0#u64).to_slice from rfl, run]

theorem normalizeWordHoldsWithContracts
    (widen : ExactDecimalArithmeticPremises.FromU32Premise feelite_decnum.I128.Insts.CoreConvertFromU32.from)
    (signed : Feelite.DecimalNormalization.NormalizeSignedCast)
    (unsigned : Feelite.DecimalNormalization.NormalizeUnsignedCast)
    (mul : CarryingMulAddPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise feelite_decnum.core.slice.Slice.first_mut) :
    NormalizePremise U64.Insts.Feelite_decnumFixed_exactNormalizedWorkspace.normalize
      (fun n : U64 => n.val) (fun _ => True) := by
  apply NormalizeArithmeticContract.normalizationOfLeavesWithCasts
    U64.Insts.Feelite_decnumFixed_exactNormalizedNormalization _ _ signed unsigned
  · intro c _
    change Result.ok (decide (c = 0#u64)) = _
    congr 1
    by_cases h : c = 0#u64
    · subst c
      rfl
    · have notVal : c.val ≠ 0 := fun eq => h (UScalar.eq_of_val_eq eq)
      simp [h, notVal]
  · exact fun c _ p _ => pad64_correct mul first c p
  · exact fun c _ => strip64_correctWithWiden widen c

theorem normalizeDoubleWordHoldsWithContracts
    (widen : ExactDecimalArithmeticPremises.FromU32Premise feelite_decnum.I128.Insts.CoreConvertFromU32.from)
    (signed : Feelite.DecimalNormalization.NormalizeSignedCast)
    (unsigned : Feelite.DecimalNormalization.NormalizeUnsignedCast)
    (trailing : @TrailingZerosContract exactPrimitives)
    (mul : CarryingMulAddPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise feelite_decnum.core.slice.Slice.first_mut) :
    NormalizePremise U128.Insts.Feelite_decnumFixed_exactNormalizedWorkspace.normalize
      (fun n : U128 => n.val) (fun _ => True) := by
  apply NormalizeArithmeticContract.normalizationOfLeavesWithCasts
    U128.Insts.Feelite_decnumFixed_exactNormalizedNormalization _ _ signed unsigned
  · intro c _
    change Result.ok (decide (c = 0#u128)) = _
    congr 1
    by_cases h : c = 0#u128
    · subst c
      rfl
    · have notVal : c.val ≠ 0 := fun eq => h (UScalar.eq_of_val_eq eq)
      simp [h, notVal]
  · exact fun c _ p _ => pad128_correct mul first c p
  · exact fun c _ => strip128_correctWithWiden widen trailing c

theorem normalizeWorkspaceHoldsWithContracts
    (signed : Feelite.DecimalNormalization.NormalizeSignedCast)
    (unsigned : Feelite.DecimalNormalization.NormalizeUnsignedCast)
    (outer : @OuterContractsFor exactPrimitives 8)
    (mul : CarryingMulAddPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise feelite_decnum.core.slice.Slice.first_mut) :
    NormalizePremise normalizeWorkspace workspaceMagnitude WorkspaceDomain :=
  NormalizeArithmeticContract.normalizationOfLeavesWithCasts workspaceNormalizationInst
    workspaceMagnitude WorkspaceDomain signed unsigned workspaceZero
    (fun c domain p _ => workspacePad mul first c domain p)
    (fun c domain limit _ => workspaceStrip outer c domain limit)

section ExtractedStandardBodies

private theorem signedCast : Feelite.DecimalNormalization.NormalizeSignedCast := by
  intro e
  obtain ⟨ok, refused⟩ := ExactArithmeticStd.toI64 e
  exact ⟨ok, fun h => ⟨(), refused h⟩⟩

private theorem unsignedCast : Feelite.DecimalNormalization.NormalizeUnsignedCast :=
  fun e lo hi => (ExactArithmeticStd.toU64 e).1 ⟨lo, hi⟩

theorem paddingHolds
    (trailing : @TrailingZerosContract exactPrimitives)
    (search : SliceSearch.LastIndex ArithmeticWordSearch.find) :
    DecimalPadding.RemovesZeros ExactDecimalArithmeticSpec.coefficientValue
      feelite_decnum.decimal_factors.Uint256.remove_decimal_padding := by
  exact paddingHoldsWithWiden ExactArithmeticStd.fromU32 trailing search

theorem strip64_correct (c : U64) (limit : I128) (nonneg : 0 ≤ limit.val) (positive : 0 < c.val) :
    ∃ r, U64.Insts.Feelite_decnumFixed_exactNormalizedNormalization.strip c limit = .ok r ∧
      StripObservation c.val limit r := by
  exact strip64_correctWithWiden ExactArithmeticStd.fromU32 c limit nonneg positive

theorem strip128_correct (trailing : @TrailingZerosContract exactPrimitives)
    (c : U128) (limit : I128) (nonneg : 0 ≤ limit.val) (positive : 0 < c.val) :
    ∃ r, U128.Insts.Feelite_decnumFixed_exactNormalizedNormalization.strip c limit = .ok r ∧
      StripObservation c.val limit r := by
  exact strip128_correctWithWiden ExactArithmeticStd.fromU32 trailing c limit nonneg positive

theorem normalizeWordHolds
    (mul : CarryingMulAddPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise feelite_decnum.core.slice.Slice.first_mut) :
    NormalizePremise U64.Insts.Feelite_decnumFixed_exactNormalizedWorkspace.normalize
      (fun n : U64 => n.val) (fun _ => True) := by
  exact normalizeWordHoldsWithContracts ExactArithmeticStd.fromU32 signedCast unsignedCast mul first

theorem normalizeDoubleWordHolds
    (trailing : @TrailingZerosContract exactPrimitives)
    (mul : CarryingMulAddPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise feelite_decnum.core.slice.Slice.first_mut) :
    NormalizePremise U128.Insts.Feelite_decnumFixed_exactNormalizedWorkspace.normalize
      (fun n : U128 => n.val) (fun _ => True) := by
  exact normalizeDoubleWordHoldsWithContracts ExactArithmeticStd.fromU32 signedCast unsignedCast trailing mul first

theorem normalizeWorkspaceHolds (outer : @OuterContractsFor exactPrimitives 8)
    (mul : CarryingMulAddPremise feelite_decnum.core.num.U64.carrying_mul_add)
    (first : FirstMutPremise feelite_decnum.core.slice.Slice.first_mut) :
    NormalizePremise normalizeWorkspace workspaceMagnitude WorkspaceDomain := by
  exact normalizeWorkspaceHoldsWithContracts signedCast unsignedCast outer mul first

#print axioms paddingHolds

end ExtractedStandardBodies

#print axioms stripWordHolds
#print axioms stripDoubleWordHolds
end Feelite.ArithmeticNormalizePadding
