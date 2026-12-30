import DecimalPowerTable
import DecimalDigitCount
import DivisionLimbQuotientNarrow
import IntegerProjectionDiscard

namespace Feelite.LimbDigitCount

open Aeneas Aeneas.Std Result
open feelite_decnum (Uint256)
open DivisionCorePremises (radix wordsValue)
open DivisionProof (checked Trimmed)
open DivisionSpec (coefficientValue)

noncomputable abbrev digits := LimbDigitsCall.decimal_limb.Uint256.digits

def BitWidth (f : U64 → Result U32) : Prop :=
  ∀ x : U64, ∃ b, f x = .ok b ∧ b.val = if x.val = 0 then 0 else Nat.log 2 x.val + 1

abbrev Widen := ∀ x : U32, ∃ v, feelite_decnum.I64.Insts.CoreConvertFromU32.from x = .ok v ∧
  v.val = (x.val : ℤ)

private theorem width_correct (c : DivisionLimbQuotientNarrow.CmpRPosition)
    (bitWidth : BitWidth LimbDigitsCall.core.num.U64.bit_width) (w : Uint256) :
    ∃ b, LimbDigitsCall.payload.coefficient_width w.to_slice = .ok b ∧ b.val ≤ 256 ∧
      (b.val = 0 ↔ coefficientValue w = 0) ∧
      (0 < b.val → 2 ^ (b.val - 1) ≤ coefficientValue w ∧ coefficientValue w < 2 ^ b.val) := by
  let s := w.to_slice
  have len : s.val.length = 4 := DivisionProof.uint256_slice_length w
  have value : wordsValue s.val = coefficientValue w := by simp [s, DivisionProof.coefficient_words]
  obtain ⟨count, used, trim⟩ := DivisionLimbQuotientNarrow.integer_words_correct_std c s (Or.inl len)
  unfold LimbDigitsCall.payload.coefficient_width
  rw [used, Std.bind_ok]
  by_cases zero : count = 0#usize
  · rw [ite_eq_left zero]
    have hv := trim.value
    rw [value] at hv
    simp [zero] at hv
    exact ⟨0#u128, rfl, by decide, by simp [← hv], by simp⟩
  · rw [ite_eq_right zero]
    have countPos : 0 < count.val := by scalar_tac
    have countBound : count.val ≤ 4 := len ▸ trim.1
    obtain ⟨j, decrement, vj, _⟩ := checked (Usize.sub_spec (x := count) (y := 1#usize) (by scalar_tac))
    change j.val = count.val - 1 at vj
    have hj : j.val < s.val.length := by omega
    obtain ⟨word, read, vw⟩ := checked (Slice.index_usize_spec s j hj)
    have last : (s.val.take count.val).getLast? = some word := by
      rw [List.getLast?_take, ite_eq_right (by omega), ← vj, List.getElem?_eq_getElem hj, ← vw]
      rfl
    obtain ⟨bits, hbits, vbits⟩ := bitWidth word
    have nz := trim.2.2 word last
    rw [ite_eq_right nz] at vbits
    have lo : 2 ^ (bits.val - 1) ≤ word.val := by
      rw [vbits, Nat.add_sub_cancel]
      exact Nat.pow_log_le_self 2 nz
    have hi : word.val < 2 ^ bits.val := by
      rw [vbits]
      exact Nat.lt_pow_succ_log_self (by decide) _
    have wordBound := U64.lt_succ_max word
    have bitBound : bits.val ≤ 64 := by
      rw [vbits]
      exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow nz wordBound)
    have bitPos : 0 < bits.val := by omega
    let count128 := UScalar.cast .U128 count
    let bits128 := UScalar.cast .U128 bits
    have vc : count128.val = count.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq .U128 _ (by scalar_tac)
    have vbits128 : bits128.val = bits.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq .U128 _ (by scalar_tac)
    obtain ⟨whole, hwhole, vwhole, _⟩ := checked (U128.sub_spec (x := count128) (y := 1#u128) (by scalar_tac))
    change whole.val = count128.val - 1 at vwhole
    obtain ⟨shift, hshift, vshift⟩ := checked (U128.mul_spec (x := whole) (y := 64#u128) (by scalar_tac))
    change shift.val = whole.val * 64 at vshift
    obtain ⟨b, hb, vb⟩ := checked (U128.add_spec (x := shift) (y := bits128) (by scalar_tac))
    change b.val = shift.val + bits128.val at vb
    have bWidth : b.val = 64 * j.val + bits.val := by omega
    have bPos : 0 < b.val := by omega
    have bBound : b.val ≤ 256 := by omega
    have countEq : count.val = j.val + 1 := by omega
    have place : radix ^ j.val = 2 ^ (64 * j.val) := by rw [radix, ← pow_mul]
    have lowerLen : (s.val.take j.val).length = j.val := by
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
    have lowerBound := DivisionCorePremises.wordsValue_lt (s.val.take j.val)
    rw [lowerLen] at lowerBound
    have represented : coefficientValue w =
        wordsValue (s.val.take j.val) + radix ^ j.val * word.val := by
      rw [← value, ← trim.value, countEq, List.take_succ_eq_append_getElem hj, ← vw,
        DivisionProof.words_append, lowerLen, DivisionProof.words_cons, DivisionProof.words_nil,
        Nat.mul_zero, Nat.add_zero]
    have interval : 2 ^ (b.val - 1) ≤ coefficientValue w ∧ coefficientValue w < 2 ^ b.val := by
      constructor
      · rw [show b.val - 1 = 64 * j.val + (bits.val - 1) by omega,
          pow_add, ← place, represented]
        exact (Nat.mul_le_mul_left _ lo).trans (Nat.le_add_left _ _)
      · rw [bWidth, pow_add, ← place, represented]
        calc
          _ < radix ^ j.val + radix ^ j.val * word.val := Nat.add_lt_add_right lowerBound _
          _ = radix ^ j.val * (word.val + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hi)
    have nonzero : coefficientValue w ≠ 0 :=
      Nat.ne_of_gt ((Nat.pow_pos (by decide : 0 < 2)).trans_le interval.1)
    refine ⟨b, ?_, bBound, by simp [bPos.ne', nonzero], fun _ => interval⟩
    simp only [decrement, Std.bind_ok]
    change Std.bind (s.index_usize j) _ = _
    simp only [read, hbits, Std.bind_ok, Std.lift]
    change Std.bind (count128 - 1#u128) _ = _
    simp only [hwhole, hshift, Std.bind_ok]
    exact hb

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem estimate_bounds (b : Fin 257) :
    0 < b.val →
      let t := (b.val * 1233) >>> 12
      t ≤ 77 ∧ 10 ^ t ≤ 2 ^ b.val ∧ 2 ^ b.val < 10 ^ (t + 1) ∧
        (0 < t → 10 ^ (t - 1) ≤ 2 ^ (b.val - 1)) := by
  revert b
  decide

private theorem estimate_correct (width : U32) (bound : width.val ≤ 256) :
    ∃ estimate, LimbDigitsCall.decimal_limb.estimate_decimal_digits width = .ok estimate ∧
      estimate.val = (width.val * 1233) >>> 12 := by
  obtain ⟨scaled, scaleRun, vscaled⟩ := checked
    (U32.mul_spec (x := width) (y := 1233#u32) (by scalar_tac))
  change scaled.val = width.val * 1233 at vscaled
  obtain ⟨estimate, shiftRun, vestimate, _⟩ := checked
    (U32.ShiftRight_IScalar_spec scaled 12#i32 (by decide) (by decide))
  change estimate.val = scaled.val >>> 12 at vestimate
  exact ⟨estimate, by rw [LimbDigitsCall.decimal_limb.estimate_decimal_digits, scaleRun,
    Std.bind_ok, shiftRun], vscaled ▸ vestimate⟩

private theorem estimate_log (n b t : Nat) (bound : b ≤ 256)
    (zero : b = 0 ↔ n = 0)
    (interval : 0 < b → 2 ^ (b - 1) ≤ n ∧ n < 2 ^ b)
    (estimate : t = (b * 1233) >>> 12) :
    t ≤ 77 ∧ t + (if n = 0 ∨ 10 ^ t ≤ n then 1 else 0) = Nat.log 10 n + 1 := by
  by_cases hz : n = 0
  · have hb := zero.mpr hz
    simp [hb] at estimate
    simp [hz, estimate]
  · have hb : 0 < b := Nat.pos_of_ne_zero (mt zero.mp hz)
    have ⟨ht, _, up, down⟩ := estimate_bounds ⟨b, by omega⟩ hb
    change (b * 1233) >>> 12 ≤ 77 at ht
    have ⟨lo, hi⟩ := interval hb
    rw [← estimate] at ht up down
    refine ⟨ht, ?_⟩
    simp only [hz, false_or]
    split
    · rw [Nat.log_eq_of_pow_le_of_lt_pow (by assumption) (hi.trans up)]
    · have small : n < 10 ^ t := by omega
      have htpos : 0 < t := by
        by_contra! h
        rw [show t = 0 by omega, pow_zero] at small
        omega
      have low := (down htpos).trans lo
      have high : n < 10 ^ (t - 1 + 1) := by rwa [show t - 1 + 1 = t by omega]
      rw [Nat.log_eq_of_pow_le_of_lt_pow low high]
      omega

private theorem add_digit (widen : Widen) (estimate : U32) (n : Nat)
    (bound : estimate.val ≤ 77)
    (value : estimate.val + (if n = 0 ∨ 10 ^ estimate.val ≤ n then 1 else 0) = Nat.log 10 n + 1) :
    ∃ d, (do
      let count ← feelite_decnum.I64.Insts.CoreConvertFromU32.from estimate
      count + (if n = 0 ∨ 10 ^ estimate.val ≤ n then 1#i64 else 0#i64)) = .ok d ∧
      d.val = ((Nat.log 10 n + 1 : ℕ) : ℤ) ∧ 1 ≤ d.val ∧ d.val ≤ 78 := by
  obtain ⟨count, run, vcount⟩ := widen estimate
  let increment := if n = 0 ∨ 10 ^ estimate.val ≤ n then 1#i64 else 0#i64
  have vi : increment.val = (if n = 0 ∨ 10 ^ estimate.val ≤ n then 1 else 0 : Nat) := by
    unfold increment
    split <;> decide
  have bounds : 0 ≤ increment.val ∧ increment.val ≤ 1 := by
    rw [vi]
    split <;> decide
  obtain ⟨d, add, vd⟩ := checked (I64.add_spec (x := count) (y := increment)
    (by scalar_tac) (by scalar_tac))
  change d.val = count.val + increment.val at vd
  refine ⟨d, ?_, by omega, by omega, by omega⟩
  rw [run, bind_tc_ok]
  exact add

open private coefficient_u128_correct power10_u128_correct from IntegerProjectionDiscard

private theorem narrow_width (n : U128) :
    ∃ b, (128#u32 - core.num.U128.leading_zeros n : Result U32) = .ok b ∧ b.val ≤ 128 ∧
      (b.val = 0 ↔ n.val = 0) ∧
      (0 < b.val → 2 ^ (b.val - 1) ≤ n.val ∧ n.val < 2 ^ b.val) := by
  let zeros := core.num.U128.leading_zeros n
  have zeq : n.bv = 0 ↔ n.val = 0 := BitVec.toNat_inj.symm
  have zval : zeros.val = if n.val = 0 then 128 else 128 - Nat.log 2 n.val - 1 := by
    change (BitVec.ofNat 32 n.bv.leadingZeros).toNat = _
    rw [BitVec.toNat_ofNat]
    unfold BitVec.leadingZeros
    by_cases hz : n.val = 0
    · rw [ite_eq_left hz, ite_eq_left (zeq.mpr hz)]
    · rw [ite_eq_right hz, ite_eq_right (mt zeq.mp hz)]
      exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨b, run, vb, _⟩ := checked (U32.sub_spec (x := 128#u32) (y := zeros) (by
    change zeros.val ≤ 128
    rw [zval]
    split <;> omega))
  change b.val = 128 - zeros.val at vb
  have bits : b.val = if n.val = 0 then 0 else Nat.log 2 n.val + 1 := by
    by_cases hz : n.val = 0
    · rw [ite_eq_left hz] at zval ⊢
      omega
    · rw [ite_eq_right hz] at zval ⊢
      have narrow : n.val < 2 ^ 128 := U128.lt_succ_max n
      have hlog := Nat.log_lt_of_lt_pow hz narrow
      omega
  refine ⟨b, run, by omega, ?_, ?_⟩
  · rw [bits]
    split <;> omega
  · intro positive
    have hz : n.val ≠ 0 := by intro h; simp [h] at bits; omega
    rw [ite_eq_right hz] at bits
    rw [bits, Nat.add_sub_cancel]
    exact ⟨Nat.pow_log_le_self 2 hz, Nat.lt_pow_succ_log_self (by decide) _⟩

private theorem digits_u128_correct (widen : Widen) (n : U128) :
    ∃ d, LimbDigitsCall.decimal_limb.digits_u128 n = .ok d ∧
      d.val = ((Nat.log 10 n.val + 1 : ℕ) : ℤ) ∧ 1 ≤ d.val ∧ d.val ≤ 78 := by
  obtain ⟨width, widthRun, widthBound, zero, interval⟩ := narrow_width n
  have wb : width.val ≤ 256 := widthBound.trans (by decide)
  obtain ⟨estimate, estimateRun, ve⟩ := estimate_correct width wb
  have ⟨bound, value⟩ := estimate_log n.val width.val estimate.val wb zero interval ve
  obtain ⟨d, run, vd⟩ := add_digit widen estimate n.val bound value
  obtain ⟨count, countRun, _⟩ := widen estimate
  rw [countRun, bind_tc_ok] at run
  refine ⟨d, ?_, vd⟩
  unfold LimbDigitsCall.decimal_limb.digits_u128
  simp only [Std.lift, Std.bind_ok]
  change Std.bind (128#u32 - core.num.U128.leading_zeros n : Result U32) _ = _
  rw [widthRun, Std.bind_ok, estimateRun, Std.bind_ok]
  by_cases hz : n = 0#u128
  · have nv : n.val = 0 := by rw [hz]; rfl
    rw [ite_eq_left hz, Std.bind_ok, countRun, Std.bind_ok]
    simpa only [ite_eq_left (Or.inl nv : n.val = 0 ∨ 10 ^ estimate.val ≤ n.val)] using run
  · have nv : n.val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq h)
    have small : estimate.val ≤ 38 := by
      rw [ve, Nat.shiftRight_eq_div_pow]
      omega
    obtain ⟨power, powerRun, vp⟩ := power10_u128_correct estimate small
    rw [ite_eq_right hz, powerRun, Std.bind_ok]
    change (Std.bind (if n ≥ power then .ok 1#i64 else .ok 0#i64) _) = _
    have ge : n ≥ power ↔ 10 ^ estimate.val ≤ n.val := by
      change power.val ≤ n.val ↔ _
      rw [vp]
    by_cases enough : n ≥ power
    · rw [ite_eq_left enough, Std.bind_ok, countRun, Std.bind_ok]
      simpa only [nv, false_or, ite_eq_left (ge.mp enough)] using run
    · rw [ite_eq_right enough, Std.bind_ok, countRun, Std.bind_ok]
      simpa only [nv, false_or, ite_eq_right (mt ge.mpr enough)] using run

theorem computed (c : DivisionLimbQuotientNarrow.CmpRPosition) (widen : Widen)
    (bitWidth : BitWidth LimbDigitsCall.core.num.U64.bit_width) (w : Uint256) :
    ∃ d, digits w = .ok d ∧ d.val = ((Nat.log 10 (coefficientValue w) + 1 : ℕ) : ℤ) ∧
      1 ≤ d.val ∧ d.val ≤ 78 := by
  obtain ⟨lo, hi, upper, top, words⟩ := DivisionProof.four_words w.val w.property
  unfold digits LimbDigitsCall.decimal_limb.Uint256.digits
  have read (i : Usize) (bound : i.val < 4) :
      w.index_usize i = .ok ([lo, hi, upper, top][i.val]'(by simpa using bound)) := by
    rw [Array.index_usize, Array.getElem?_Usize_eq, words, List.getElem?_eq_getElem]
  simp only [read 0#usize (by decide), read 1#usize (by decide),
    read 2#usize (by decide), read 3#usize (by decide),
    show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
    show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl,
    List.getElem_cons_zero, List.getElem_cons_succ, Std.lift, Std.bind_ok]
  by_cases narrow : upper ||| top = 0#u64
  · obtain ⟨u, t⟩ := (DivisionProof.or_zero upper top).mp narrow
    obtain ⟨number, pack, vp⟩ := coefficient_u128_correct lo hi
    have value : coefficientValue w = number.val := by
      rw [DivisionProof.coefficient_words, words, vp]
      change lo.val + radix * (hi.val + radix * (upper.val + radix * (top.val + radix * 0))) = _
      have same : NumberMultiply.radix = radix := rfl
      simp [u, t, show (0#u64).val = 0 from rfl, same]
    rw [ite_eq_left narrow, pack, Std.bind_ok, value]
    exact digits_u128_correct widen number
  · have nz : coefficientValue w ≠ 0 := by
      intro zero
      rw [DivisionProof.coefficient_words, words] at zero
      change lo.val + 18446744073709551616 *
        (hi.val + 18446744073709551616 * (upper.val + 18446744073709551616 * top.val)) = 0 at zero
      apply narrow
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_or, show upper.val = 0 by omega, show top.val = 0 by omega]
      rfl
    obtain ⟨b, widthRun, hb, hzero, hwidth⟩ := width_correct c bitWidth w
    let width := UScalar.cast .U32 b
    have vwidth : width.val = b.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq .U32 _ (by scalar_tac)
    obtain ⟨estimate, estimateRun, ve⟩ := estimate_correct width (vwidth ▸ hb)
    rw [vwidth] at ve
    have ⟨bound, value⟩ := estimate_log (coefficientValue w) b.val estimate.val hb hzero hwidth ve
    obtain ⟨table, tableRun, rows⟩ := DecimalPowerTable.powers10_correct
    let index := UScalar.cast .Usize estimate
    have vi : index.val = estimate.val := U32.cast_Usize_val_eq estimate
    obtain ⟨power, indexRun, vpower⟩ := checked (Array.index_usize_spec table index (by
      change index.val < table.val.length
      rw [table.property, vi]
      change estimate.val < 78
      omega))
    have threshold : coefficientValue power = 10 ^ estimate.val := by
      rw [DivisionProof.coefficient_words, vpower, rows index.val (by rw [vi]; omega), vi]
    obtain ⟨order, cmpRun, cmp⟩ := DivisionLimbQuotientNarrow.cmp_mag_correct_std c w power
    rw [threshold] at cmp
    have ge : order ≥ 0#i8 ↔ 10 ^ estimate.val ≤ coefficientValue w := by
      change (0 : Int) ≤ order.val ↔ _
      simpa only [not_lt] using not_congr cmp
    obtain ⟨d, run, vd⟩ := add_digit widen estimate (coefficientValue w) bound value
    refine ⟨d, ?_, vd⟩
    rw [ite_eq_right narrow, widthRun, Std.bind_ok, estimateRun, Std.bind_ok]
    obtain ⟨count, countRun, _⟩ := widen estimate
    rw [countRun, Std.bind_ok, tableRun, Std.bind_ok, indexRun, Std.bind_ok, cmpRun, Std.bind_ok]
    rw [countRun, bind_tc_ok] at run
    simpa only [core.convert.num.FromI64Bool.from, decide_eq_true_eq, ge, nz, false_or] using run

theorem decimal_digits (c : DivisionLimbQuotientNarrow.CmpRPosition) (widen : Widen)
    (bitWidth : BitWidth LimbDigitsCall.core.num.U64.bit_width) :
    LogIntervalKernelSpec.Digits digits ∧ DecimalDigitCount.Zero digits := by
  apply (DecimalDigitCount.exact_iff _).mp
  intro w
  obtain ⟨d, h, eq, _⟩ := computed c widen bitWidth w
  exact ⟨d, h, eq⟩

theorem writer_iff (c : DivisionLimbQuotientNarrow.CmpRPosition) (widen : Widen)
    (bitWidth : BitWidth LimbDigitsCall.core.num.U64.bit_width)
    (writer : PublicClassificationPremises.CoefficientDigitsPremise
      PowerWriter.feelite_decnum.fixed_decimal_coefficient.coefficient_into_decimal) :
    DecimalDigitCount.SameWidth ↔
      ∀ w, feelite_decnum.decimal_limb.Uint256.digits w = digits w := by
  rw [DecimalDigitCount.SameWidth, DecimalDigitCount.matches_iff writer]
  constructor
  · intro complete w
    obtain ⟨d, run, value⟩ := complete w
    obtain ⟨out, call, eq, _⟩ := computed c widen bitWidth w
    rw [run, call, IScalar.eq_of_val_eq (i := d) (j := out) (value.trans eq.symm)]
  · intro link w
    obtain ⟨d, call, eq, _⟩ := computed c widen bitWidth w
    exact ⟨d, (link w).trans call, eq⟩

end Feelite.LimbDigitCount

#print axioms Feelite.LimbDigitCount.computed
#print axioms Feelite.LimbDigitCount.decimal_digits
#print axioms Feelite.LimbDigitCount.writer_iff
