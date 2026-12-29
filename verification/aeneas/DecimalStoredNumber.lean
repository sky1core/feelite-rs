import NumberStorageProof
import PublicClassificationPremises
import PublicClassificationProof
import Batteries.Tactic.OpenPrivate

namespace Feelite.DecimalStoredNumber

open Aeneas Aeneas.Std DecimalStorage PublicClassificationSpec
open PublicClassificationProof
open feelite.number.render_segments
open PublicClassificationProof (within outside)
open PublicClassificationSpecIndependent (digitCount magnitude_at_least stripTens)
open private decimalDigits_mul_pow from PublicClassificationSpecEquivalence
open RestatementView (storageFields toFixed)
open feelite.number.decimal_text (stored_number stored_narrow_number classify_number stored_domain)
open feelite.feelite_decnum (Uint256)
open feelite.feelite_decnum.fixed_exact.normalized (NarrowDecimal ExactDecimal)
open private checked from NumberStorageProof

def rational (n : FixedExactDecimal) : ℚ :=
  ((if n.negative then -(coefficientValue n.coefficient : ℤ)
    else coefficientValue n.coefficient : ℤ) : ℚ) * (10 : ℚ) ^ n.exponent.val

def StorageResult (n : FixedExactDecimal)
    (run : Result (Option feelite.number.NumberStorage)) : Prop :=
  ∃ r, allowedResult (coefficientValue n.coefficient) n.exponent.val r ∧
    classify_number n.coefficient n.exponent = .ok r ∧
    (Fits 76 (rational n) →
      ∃ stored, run = .ok (some stored) ∧ storageFields stored = (n, r)) ∧
    (¬ Fits 76 (rational n) → run = .ok none)

theorem count_iff (c : ℕ) (e : ℤ) (limit : ℕ) (pos : 0 < limit) :
    within limit (decimalDigits c e) ↔ Fits limit (PublicClassificationSpecIndependent.valueOf c e) := by
  by_cases hc : c = 0
  · subst c
    exact iff_of_true (by simp [within, outside, decimalDigits]; omega)
      (by simpa [PublicClassificationSpecIndependent.valueOf] using zero limit)
  let m := (stripTens c c).1
  let k := (stripTens c c).2
  let t := e + (k : ℤ)
  let s := digitCount m
  have hm : ¬ 10 ∣ m := PublicClassificationSpecIndependent.stripTens_not_dvd c c hc le_rfl
  have hm0 : m ≠ 0 := by omega
  have hform : PublicClassificationSpecIndependent.IsNormalForm
      (PublicClassificationSpecIndependent.valueOf c e) (m : ℤ) t :=
    PublicClassificationSpecIndependent.valueOf_normalForm c e hc
  have hd : decimalDigits c e =
      ⟨false, (s : ℤ) + t - 1, s, max 1 ((s : ℤ) + t).toNat, (-t).toNat⟩ :=
    (congrArg (fun n => decimalDigits n e)
      (PublicClassificationSpecIndependent.stripTens_eq c c)).trans (decimalDigits_mul_pow m k e hm)
  have hs : 0 < s := by
    simp [s, digitCount, List.length_pos_iff, Nat.digits_ne_nil_iff_ne_zero, hm0]
  have width : m < 10 ^ limit ↔ s ≤ limit :=
    (Nat.digits_length_le_iff (by decide : 1 < (10 : ℕ)) m).symm
  have upper : |((m : ℤ) : ℚ) * 10 ^ t| < (10 : ℚ) ^ limit ↔
      (s : ℤ) + t - 1 < (limit : ℤ) := by
    simpa only [not_le, PublicClassificationSpecIndependent.valueOf, Int.cast_natCast, zpow_natCast]
      using not_congr (magnitude_at_least m t (limit : ℤ) hm0)
  rw [hform.2, normalized hform.1, Int.natAbs_natCast, width, upper, hd]
  simp only [within, outside, true_and]
  omega

theorem fits_iff (n : FixedExactDecimal) (limit : ℕ) (pos : 0 < limit) :
    within limit (decimalDigits (coefficientValue n.coefficient) n.exponent.val) ↔
      Fits limit (rational n) := by
  rw [count_iff _ _ _ pos]
  unfold PublicClassificationSpecIndependent.valueOf rational
  cases n.negative
  · simp
  · simp only [ite_true, Int.cast_neg, Int.cast_natCast, neg_mul]
    exact ⟨neg, fun h => by simpa only [neg_neg] using neg h⟩

private theorem err (d : PublicClassificationSpec.DigitDomain) :
    feelite.core.result.Result.is_err (.Err d : Classification) = .ok true := by
  simp [feelite.core.result.Result.is_err, read_discriminant]

private theorem ok :
    feelite.core.result.Result.is_err (.Ok () : Classification) = .ok false := by
  simp [feelite.core.result.Result.is_err, read_discriminant]

private theorem stored_limit : STORED_DECIMAL_PLACES = .ok 76#i64 := by
  rw [STORED_DECIMAL_PLACES, PUBLIC_DECIMAL_PLACES]
  rfl

theorem storage_selected (n : FixedExactDecimal)
    (contracts : PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts (Fits 76 (rational n))) :
    ∃ r, allowedResult (coefficientValue n.coefficient) n.exponent.val r ∧
      classify_number n.coefficient n.exponent = .ok r ∧
      (Fits 76 (rational n) →
        ∃ stored, stored_number n = .ok (some stored) ∧ storageFields stored = (n, r) ∧
          feelite.number.NumberStorage.select n r = .ok stored) ∧
      (¬ Fits 76 (rational n) → stored_number n = .ok none) := by
  let domain := contracts.classification
  let dec := decimalDigits (coefficientValue n.coefficient) n.exponent.val
  let r := orderedClassification 38 dec
  have publicChecked := orderedClassification_checked 38 dec
  refine ⟨r, checked_public publicChecked, classifyNumber_exact domain _ _, ?_⟩
  let inst := feelite.feelite_decnum.Uint256.Insts.Feelite_decnumFixed_decimal_coefficientDecimalCoefficient
  have someRun (h : Fits 76 (rational n))
      (run : feelite.number.decimal_text.stored_domain inst n.coefficient n.exponent = .ok (some r)) :
      ∃ stored, stored_number n = .ok (some stored) ∧ storageFields stored = (n, r) ∧
        feelite.number.NumberStorage.select n r = .ok stored := by
    obtain ⟨stored, select, _, fields, _⟩ := NumberStorageProof.selected (contracts.exponent h) n r
    refine ⟨stored, ?_, fields, select⟩
    have branch := contracts.branch (some r)
    simp only at branch
    unfold stored_number
    rw [run, Std.bind_ok, branch, Std.bind_ok]
    exact (congrArg (fun m => Std.bind m (fun x => .ok (some x))) select).trans (Std.bind_ok _ _)
  have noneRun
      (run : feelite.number.decimal_text.stored_domain inst n.coefficient n.exponent = .ok none) :
      stored_number n = .ok none := by
    have branch := contracts.branch none
    simp only at branch
    unfold stored_number
    rw [run, Std.bind_ok, branch, Std.bind_ok]
    exact contracts.fromResidual
  by_cases hz : coefficientValue n.coefficient = 0
  · have fit : Fits 76 (rational n) := by
      simpa [rational, hz] using DecimalStorage.zero 76
    have rzero : r = .Ok () := by
      simp [r, dec, hz, orderedClassification, outside, decimalDigits]
    refine ⟨fun h => someRun h ?_, fun no => False.elim (no fit)⟩
    simp only [feelite.number.decimal_text.stored_domain, inst,
      feelite.feelite_decnum.Uint256.Insts.Feelite_decnumFixed_decimal_coefficientDecimalCoefficient,
      feelite.feelite_decnum.Uint256.Insts.Feelite_decnumFixed_decimal_coefficientDecimalCoefficient.is_zero,
      is_zero_eq_decide, hz, decide_true, Std.bind_ok, ite_true, rzero]
  obtain ⟨d, call, width⟩ := domain.digitCountHolds n.coefficient
  have pcall := classifyDigits_exact domain.trailingZerosHolds domain.wideningHolds n.coefficient hz d n.exponent
    PUBLIC_DECIMAL_PLACES width 38 (by decide) (by rw [PUBLIC_DECIMAL_PLACES]; rfl)
  have shape :
      feelite.number.decimal_text.stored_domain inst n.coefficient n.exponent =
        (Std.bind (feelite.core.result.Result.is_err r) fun b =>
          if b then
            Std.bind STORED_DECIMAL_PLACES fun limit =>
              Std.bind (feelite.number.decimal_text.classify_digits inst n.coefficient d n.exponent limit)
                fun result => Std.bind (feelite.core.result.Result.is_err result) fun b =>
                  if b then .ok none else .ok (some r)
          else .ok (some r)) := by
    unfold feelite.number.decimal_text.stored_domain
    simp only [inst,
      feelite.feelite_decnum.Uint256.Insts.Feelite_decnumFixed_decimal_coefficientDecimalCoefficient,
      feelite.feelite_decnum.Uint256.Insts.Feelite_decnumFixed_decimal_coefficientDecimalCoefficient.is_zero,
      feelite.feelite_decnum.Uint256.Insts.Feelite_decnumFixed_decimal_coefficientDecimalCoefficient.digits,
      is_zero_eq_decide, decide_eq_false hz, Std.bind_ok, Bool.false_eq_true, ite_false, call, pcall]
    rfl
  cases hr : r with
  | Ok u =>
    cases u
    have fit : Fits 38 (rational n) := (fits_iff n 38 (by decide)).mp ((checked_ok publicChecked).mp hr)
    refine ⟨fun h => ?_, fun no => False.elim (no (fit.widen (by decide)))⟩
    have run : feelite.number.decimal_text.stored_domain inst n.coefficient n.exponent = .ok (some r) := by
      rw [shape, hr, ok, Std.bind_ok]
      rfl
    simpa only [hr] using someRun h run
  | Err error =>
    let result := orderedClassification 76 dec
    have scall := classifyDigits_exact domain.trailingZerosHolds domain.wideningHolds n.coefficient hz d n.exponent
      76#i64 width 76 (by decide) (by rfl)
    have storedFits := (checked_ok (orderedClassification_checked 76 dec)).trans (fits_iff n 76 (by decide))
    change result = .Ok () ↔ Fits 76 (rational n) at storedFits
    have call76 : feelite.number.decimal_text.classify_digits inst n.coefficient d n.exponent
        76#i64 = .ok result := scall
    simp only [hr, err, Std.bind_ok, ite_true, stored_limit, call76] at shape
    cases hs : result with
    | Ok u =>
      cases u
      refine ⟨fun h => ?_, fun no => False.elim (no (storedFits.mp hs))⟩
      have run : feelite.number.decimal_text.stored_domain inst n.coefficient n.exponent = .ok (some r) := by
        rw [shape, hs, ok, Std.bind_ok, hr]
        rfl
      simpa only [hr] using someRun h run
    | Err d =>
      exact ⟨(fun fit => by cases hs.symm.trans (storedFits.mpr fit)),
        fun _ => noneRun (by rw [shape, hs, err, Std.bind_ok]; rfl)⟩

theorem storage :
    ∀ n, PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts (Fits 76 (rational n)) →
      StorageResult n (stored_number n) := by
  intro n contracts
  obtain ⟨r, allowed, classify, someCase, noneCase⟩ := storage_selected n contracts
  refine ⟨r, allowed, classify, ?_, noneCase⟩
  intro fit
  obtain ⟨value, run, fields, _⟩ := someCase fit
  exact ⟨value, run, fields⟩

private def low (c : U128) : U64 := ⟨BitVec.ofNat 64 (c.val % 2 ^ 64)⟩

private def high (c : U128) : U64 := ⟨BitVec.ofNat 64 (c.val / 2 ^ 64)⟩

private theorem high_bound (c : U128) : c.val / 2 ^ 64 < 2 ^ 64 := by
  rw [Nat.div_lt_iff_lt_mul (by decide)]
  exact c.hBounds

private theorem low_value (c : U128) : (low c).val = c.val % 2 ^ 64 := by
  change (BitVec.ofNat 64 (c.val % 2 ^ 64)).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_mod]

private theorem high_value (c : U128) : (high c).val = c.val / 2 ^ 64 := by
  change (BitVec.ofNat 64 (c.val / 2 ^ 64)).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (high_bound c)]

private abbrev fixed (n : NarrowDecimal) := toFixed (.Narrow n)

private theorem narrow_words (n : NarrowDecimal) :
    (fixed n).coefficient.val = [low n.coefficient, high n.coefficient, 0#u64, 0#u64] := rfl

private theorem narrow_value (n : NarrowDecimal) :
    PublicClassificationSpec.coefficientValue (fixed n).coefficient = n.coefficient.val := by
  unfold PublicClassificationSpec.coefficientValue
  rw [narrow_words]
  change (low n.coefficient).val + 2 ^ 64 * (high n.coefficient).val = _
  rw [low_value, high_value, Nat.mod_add_div]

private theorem packed (c : U128) :
    feelite.feelite_decnum.decimal_limb.coefficient_u128 (low c) (high c) = .ok c := by
  let hi := core.convert.num.FromU128U64.from (high c)
  let lo := core.convert.num.FromU128U64.from (low c)
  obtain ⟨shifted, run, value, _⟩ := checked
    (U128.ShiftLeft_IScalar_spec hi 64#i32 (by decide) (by decide))
  have hiVal : hi.val = c.val / 2 ^ 64 := (U64.cast_U128_val_eq _).trans (high_value c)
  have loVal : lo.val = c.val % 2 ^ 64 := (U64.cast_U128_val_eq _).trans (low_value c)
  have fits : (c.val / 2 ^ 64) <<< 64 < U128.size := by
    rw [Nat.shiftLeft_eq, U128.size, U128.numBits, UScalarTy.numBits]
    have bound := high_bound c
    omega
  change shifted.val = (hi.val <<< 64) % U128.size at value
  rw [hiVal, Nat.mod_eq_of_lt fits] at value
  have same : shifted ||| lo = c := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_or, value, loVal,
      ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt c.val (by decide : 0 < (2 ^ 64 : Nat))),
      Nat.shiftLeft_eq, Nat.add_comm, Nat.mul_comm (c.val / 2 ^ 64)]
    exact Nat.mod_add_div _ _
  simp only [feelite.feelite_decnum.decimal_limb.coefficient_u128, Std.lift, Std.bind_ok]
  change Std.bind (hi <<< 64#i32) _ = _
  rw [run, Std.bind_ok, same]

private theorem into_fixed (n : NarrowDecimal) : ExactDecimal.into_fixed (.Narrow n) = .ok (fixed n) := by
  obtain ⟨upper, shifted, value, _⟩ := checked
    (U128.ShiftRight_IScalar_spec n.coefficient 64#i32 (by decide) (by decide))
  change upper.val = n.coefficient.val >>> 64 at value
  rw [Nat.shiftRight_eq_div_pow] at value
  have lo : UScalar.cast .U64 n.coefficient = low n.coefficient := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, low_value]
    rfl
  have hi : UScalar.cast .U64 upper = high n.coefficient := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, high_value, value]
    change (n.coefficient.val / 2 ^ 64) % (2 ^ 64) = n.coefficient.val / 2 ^ 64
    exact Nat.mod_eq_of_lt (high_bound n.coefficient)
  simp only [ExactDecimal.into_fixed, Std.lift, Std.bind_ok, shifted, lo, hi]
  rfl

private theorem read_word (n : NarrowDecimal) (i : Usize) (within : i.val < 4) :
    Array.index_usize (fixed n).coefficient i =
      .ok ([low n.coefficient, high n.coefficient, 0#u64, 0#u64][i.val]'(by simpa using within)) := by
  unfold Array.index_usize
  rw [Array.getElem?_Usize_eq, narrow_words, List.getElem?_eq_getElem]

private noncomputable abbrev instN := feelite.U128.Insts.Feelite_decnumFixed_decimal_coefficientDecimalCoefficient

private noncomputable abbrev instW := Uint256.Insts.Feelite_decnumFixed_decimal_coefficientDecimalCoefficient

private theorem digits_agree (n : NarrowDecimal) :
    instW.digits (fixed n).coefficient = instN.digits n.coefficient := by
  have h0 : Array.index_usize (fixed n).coefficient 0#usize = .ok (low n.coefficient) := read_word n _ (by decide)
  have h1 : Array.index_usize (fixed n).coefficient 1#usize = .ok (high n.coefficient) := read_word n _ (by decide)
  have h2 : Array.index_usize (fixed n).coefficient 2#usize = .ok 0#u64 := read_word n _ (by decide)
  have h3 : Array.index_usize (fixed n).coefficient 3#usize = .ok 0#u64 := read_word n _ (by decide)
  change feelite.feelite_decnum.decimal_limb.Uint256.digits (fixed n).coefficient =
    feelite.feelite_decnum.decimal_limb.digits_u128 n.coefficient
  simp only [feelite.feelite_decnum.decimal_limb.Uint256.digits, h0, h1, h2, h3, Std.bind_ok, Std.lift]
  change Std.bind (feelite.feelite_decnum.decimal_limb.coefficient_u128 (low n.coefficient)
    (high n.coefficient)) _ = _
  rw [packed, Std.bind_ok]

private theorem zero_agree (n : NarrowDecimal) :
    instW.is_zero (fixed n).coefficient = instN.is_zero n.coefficient := by
  change Uint256.is_zero (fixed n).coefficient = .ok (decide (n.coefficient = 0#u128))
  rw [PublicClassificationProof.is_zero_eq_decide, narrow_value]
  simp only [UScalar.eq_equiv, show (0#u128).val = 0 from rfl]

private theorem trailing_agree (n : NarrowDecimal) (contracts : PublicClassificationPremises.Contracts) (limit : U64) :
    instW.trailing_decimal_zeros (fixed n).coefficient limit =
      instN.trailing_decimal_zeros n.coefficient limit := by
  have h0 : Array.index_usize (fixed n).coefficient 0#usize = .ok (low n.coefficient) := read_word n _ (by decide)
  have h1 : Array.index_usize (fixed n).coefficient 1#usize = .ok (high n.coefficient) := read_word n _ (by decide)
  have h2 : Array.index_usize (fixed n).coefficient 2#usize = .ok 0#u64 := read_word n _ (by decide)
  have h3 : Array.index_usize (fixed n).coefficient 3#usize = .ok 0#u64 := read_word n _ (by decide)
  let strip := feelite.feelite_decnum.decimal_factors.strip_u128_trailing_zeros n.coefficient limit
  have shape :
      feelite.feelite_decnum.decimal_factors.Uint256.remove_decimal_padding (fixed n).coefficient limit =
        Std.bind strip (fun (c, removed) =>
          Std.bind (c >>> 64#i32) (fun upper =>
            .ok (Array.make 4#usize [UScalar.cast .U64 c, UScalar.cast .U64 upper, 0#u64, 0#u64], removed))) := by
    simp only [feelite.feelite_decnum.decimal_factors.Uint256.remove_decimal_padding,
      h0, h1, h2, h3, Std.bind_ok, Std.lift]
    change Std.bind (feelite.feelite_decnum.decimal_limb.coefficient_u128 (low n.coefficient)
      (high n.coefficient)) _ = _
    rw [packed, Std.bind_ok]
    rfl
  obtain ⟨count, call, _⟩ := contracts.trailingZerosHolds (fixed n).coefficient limit
  unfold feelite.feelite_decnum.decimal_factors.Uint256.trailing_decimal_zeros at call
  rw [shape, Std.bind_assoc] at call
  obtain ⟨⟨coefficient, removed⟩, strips, tail⟩ := NumberStorageProof.bind_returned call
  obtain ⟨upper, shift, _⟩ := checked
    (U128.ShiftRight_IScalar_spec coefficient 64#i32 (by decide) (by decide))
  simp only [shift, Std.bind_ok, Std.uncurry_apply_pair] at tail
  change feelite.feelite_decnum.decimal_factors.Uint256.trailing_decimal_zeros (fixed n).coefficient limit =
    Std.bind strip (fun (_, removed) => .ok removed)
  unfold feelite.feelite_decnum.decimal_factors.Uint256.trailing_decimal_zeros
  rw [shape, Std.bind_assoc, call, strips, Std.bind_ok]
  exact tail.symm

theorem stored_narrow_eq (n : NarrowDecimal) (contracts : PublicClassificationPremises.Contracts) :
    stored_narrow_number n = stored_number (fixed n) := by
  have domain :
      stored_domain instN n.coefficient n.exponent =
        stored_domain instW (fixed n).coefficient n.exponent := by
    have zeroEq := zero_agree n
    have digitsEq := digits_agree n
    have zerosEq := trailing_agree n contracts
    simp only at zeroEq digitsEq zerosEq
    unfold stored_domain feelite.number.decimal_text.classify_digits
    simp only [zeroEq, digitsEq, zerosEq]
  simp only [stored_narrow_number, stored_number, domain, into_fixed, Std.bind_ok]
  rfl

theorem stored_exact_eq (d : ExactDecimal) (contracts : PublicClassificationPremises.Contracts) :
    (match d with
     | .Narrow n => stored_narrow_number n
     | .Wide n => stored_number n) = stored_number (toFixed d) := by
  cases d with
  | Narrow n => exact stored_narrow_eq n contracts
  | Wide n => rfl

theorem narrowStorage :
  ∀ n : NarrowDecimal,
    let d := RestatementView.toFixed (ExactDecimal.Narrow n)
    PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts (Fits 76 (rational d)) →
    StorageResult d (stored_narrow_number n) := by
  intro n d contracts
  rw [stored_narrow_eq n contracts.classification]
  exact storage d contracts

end Feelite.DecimalStoredNumber

#print axioms Feelite.DecimalStoredNumber.count_iff
#print axioms Feelite.DecimalStoredNumber.storage
