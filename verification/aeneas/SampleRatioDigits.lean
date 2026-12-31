import SampleRatioProbe
import AggregateDecimalExpansionExpand
import MeanQuotientRunBase
import MeanQuotientRunSpec
import TranscendentalIntervalDivideWords
import WordDivisionTraversal
import MeanQuotientRunProof

namespace Feelite.SampleRatioDigits

open Aeneas Aeneas.Std Result ControlFlow
open MeanQuotientRunSpec (Buffer)
open DivisionCorePremises (wordsValue radix)
open DivisionProof (checked multiply_add_correct words_cons words_nil words_append)
open MeanQuotientRun (next_some next_none)
open feelite_decnum
open feelite_decnum.fixed_sqrt.sample_ratio
open feelite_decnum.fixed_division.mean_quotient (append_stream_digit)
open private update from WordDivisionTraversal

theorem ratio_words_value (value : U128) :
    ∃ out, ratio_words value = ok out ∧ wordsValue out.val = value.val := by
  let high : U128 := UScalar.ofNatCore (value.val / 2 ^ 64)
    ((Nat.div_le_self ..).trans_lt value.bv.isLt)
  have highVal : high.val = value.val / 2 ^ 64 := UScalar.ofNatCore_val_eq _
  have shifted : (value >>> 64#i32 : Result U128) = ok high := by
    change UScalar.shiftRight_IScalar value 64#i32 = _
    simp only [UScalar.shiftRight_IScalar, show 0 ≤ (64#i32).val by decide,
      UScalar.shiftRight, show (64#i32).toNat = 64 from rfl,
      show 64 < UScalarTy.U128.numBits by decide, ite_true]
    apply congrArg Result.ok
    apply UScalar.eq_of_val_eq
    change (value.bv >>> (64 : Nat)).toNat = high.val
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, highVal]
    rfl
  refine ⟨Array.make 2#usize [UScalar.cast .U64 value, UScalar.cast .U64 high],
    by simp only [ratio_words, shifted, Std.lift, Std.bind_ok], ?_⟩
  rw [Array.make_val, words_cons, words_cons, words_nil]
  have highFits : value.val / 2 ^ 64 < 2 ^ 64 := by
    apply Nat.div_lt_of_lt_mul
    have valueFits : value.val < 2 ^ 128 := value.bv.isLt
    simpa only [← pow_add] using valueFits
  simp only [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, highVal, radix, mul_zero, add_zero,
    Nat.mod_eq_of_lt highFits]
  exact Nat.mod_add_div _ _

theorem scale_fraction_value (mul : AggregateDigitStreamSpec.Premise)
    (value : U128) (factor offset : U64) :
    ∃ out, scale_fraction value factor offset = ok out ∧
      wordsValue out.val = value.val * factor.val + offset.val := by
  obtain ⟨words, split, valueEq⟩ := ratio_words_value value
  obtain ⟨carry, scaled, multiply, length, scaledValue⟩ :=
    multiply_add_correct mul (Array.to_slice words) factor offset
  have two : (2#usize).val = 2 := rfl
  have listValue := DivisionProof.slice_array_val words
  have wordsLength : (Array.to_slice words).val.length = 2 := by
    rw [listValue, words.property, two]
  rw [wordsLength] at length scaledValue
  let back := Array.from_slice words scaled
  have backVal : back.val = scaled.val := Array.from_slice_val words scaled (length.trans two.symm)
  have backLength : back.length = 2 := back.property.trans two
  obtain ⟨low, readLow, lowEq⟩ := checked (Array.index_usize_spec back 0#usize
    (by rw [backLength]; decide))
  obtain ⟨high, readHigh, highEq⟩ := checked (Array.index_usize_spec back 1#usize
    (by rw [backLength]; decide))
  have splitScaled : scaled.val = [low, high] := by
    cases h : scaled.val with
    | nil => simp [h] at length
    | cons x tail =>
      cases h' : tail with
      | nil => simp [h, h'] at length
      | cons y rest =>
        have empty : rest = [] := by
          rw [h, h', List.length_cons, List.length_cons] at length
          exact List.length_eq_zero_iff.mp (by omega)
        have xl : x = low := by simpa [backVal, h, h', empty] using lowEq.symm
        have yh : y = high := by simpa [backVal, h, h', empty] using highEq.symm
        simp [empty, xl, yh]
  refine ⟨Array.make 3#usize [low, high, carry], ?_, ?_⟩
  · simp only [scale_fraction, split, Array.to_slice_mut, Std.lift, Std.bind_ok,
      Std.uncurry_apply_pair, multiply, show Array.from_slice words scaled = back from rfl,
      readLow, readHigh]
  · rw [Array.make_val, show [low, high, carry] = [low, high] ++ [carry] from rfl,
      words_append, ← splitScaled, length, words_cons, words_nil, mul_zero, add_zero,
      Nat.mul_comm (radix ^ 2) carry.val]
    rw [listValue, valueEq] at scaledValue
    exact scaledValue

theorem pack_words (lo hi : U64) :
    ∃ high : U128, (core.convert.num.FromU128U64.from hi <<< 64#i32 : Result U128) = ok high ∧
      (core.convert.num.FromU128U64.from lo ||| high).val = lo.val + radix * hi.val := by
  let high : U128 := ⟨(core.convert.num.FromU128U64.from hi).bv <<< 64⟩
  have shift : (core.convert.num.FromU128U64.from hi <<< 64#i32 : Result U128) = ok high := by
    change UScalar.shiftLeft_IScalar _ _ = _
    rfl
  have highValue : high.val = hi.val * 2 ^ 64 := by
    change ((core.convert.num.FromU128U64.from hi).bv <<< (64 : Nat)).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    change (core.convert.num.FromU128U64.from hi).val * 2 ^ 64 % 2 ^ 128 = _
    rw [core.convert.num.FromU128U64.from_val_eq]
    exact Nat.mod_eq_of_lt (by have := U64.lt_succ_max hi; omega)
  refine ⟨high, shift, ?_⟩
  change ((core.convert.num.FromU128U64.from lo).bv ||| high.bv).toNat = _
  rw [BitVec.toNat_or]
  change (core.convert.num.FromU128U64.from lo).val ||| high.val = _
  rw [core.convert.num.FromU128U64.from_val_eq, highValue, ← Nat.shiftLeft_eq, Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt (i := 64) (U64.lt_succ_max lo), Nat.shiftLeft_eq]
  simp [radix, Nat.mul_comm, Nat.add_comm]

private theorem two_words (a : Array U64 2#usize) :
    ∃ lo hi, Array.index_usize a 0#usize = ok lo ∧ Array.index_usize a 1#usize = ok hi ∧
      wordsValue a.val = lo.val + radix * hi.val := by
  have len : a.val.length = 2 := a.property
  obtain ⟨lo, readLo, loEq⟩ := checked (Array.index_usize_spec a 0#usize (by
    change 0 < a.val.length
    rw [len]
    decide))
  obtain ⟨hi, readHi, hiEq⟩ := checked (Array.index_usize_spec a 1#usize (by
    change 1 < a.val.length
    rw [len]
    decide))
  refine ⟨lo, hi, readLo, readHi, ?_⟩
  cases h : a.val with
  | nil => simp [h] at len
  | cons x tail =>
    cases h' : tail with
    | nil => simp [h, h'] at len
    | cons y rest =>
      have nil : rest = [] := by
        rw [h, h', List.length_cons, List.length_cons] at len
        exact List.length_eq_zero_iff.mp (by omega)
      have lx : lo = x := by simpa [h, h', nil] using loEq
      have hy : hi = y := by simpa [h, h', nil] using hiEq
      simp [lx, hy, nil, words_cons, words_nil]

private theorem low_word {n : Usize} (a : Array U64 n) (nonempty : 0 < n.val)
    (small : wordsValue a.val < radix) :
    ∃ lo, Array.index_usize a 0#usize = ok lo ∧ wordsValue a.val = lo.val := by
  obtain ⟨lo, read, eq⟩ := checked (Array.index_usize_spec a 0#usize (by
    change 0 < a.val.length
    rw [a.property]
    exact nonempty))
  refine ⟨lo, read, ?_⟩
  cases h : a.val with
  | nil => have := a.property; rw [h] at this; simp at this; omega
  | cons x xs =>
    rw [h, words_cons] at small
    rw [words_cons]
    have zero : wordsValue xs = 0 := by
      by_contra nz
      have := Nat.le_mul_of_pos_right radix (Nat.pos_of_ne_zero nz)
      omega
    have lx : lo = x := by simpa [h] using eq
    simp [zero, lx]

theorem digit_correct (contracts : AggregateDecimalDownshiftSpec.Contracts)
    (comparison : SignedSumAccumulatorSpec.Comparison)
    (combine : TranscendentalIntervalKernelSpec.Combine radix_carry.combine_equal_width.byOp)
    (mul : AggregateDigitStreamSpec.Premise) (r d : U128) (bound : r.val < d.val) :
    ∃ q t, ratio_digit r d = ok (q, t) ∧ q.val < 10 ∧ t.val < d.val ∧
      10 * r.val = d.val * q.val + t.val := by
  let max := core.convert.num.FromU128U64.from core.num.U64.MAX
  have limit : max.val + 1 = radix := by
    unfold max radix
    rw [core.convert.num.FromU128U64.from_val_eq]
    decide
  unfold ratio_digit
  simp only [Std.lift, Std.bind_ok]
  change (∃ q t, (if d ≤ max then _ else _) = ok (q, t) ∧ _)
  by_cases small : d ≤ max
  · rw [ite_eq_left small]
    have narrow : d.val < radix := by have : d.val ≤ max.val := small; omega
    let r64 := UScalar.cast .U64 r
    have rEq : r64.val = r.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq .U64 r (bound.trans narrow)
    obtain ⟨q, t, run, digit, rest, value⟩ :=
      AggregateDigitStream.digit_correct r64 d (by rw [rEq]; exact bound) narrow
    refine ⟨q, core.convert.num.FromU128U64.from t, ?_, digit, ?_, ?_⟩
    · simp only [r64, run, Std.bind_ok, Std.uncurry_apply_pair]
    · rwa [core.convert.num.FromU128U64.from_val_eq]
    · rwa [core.convert.num.FromU128U64.from_val_eq, ← rEq]
  · rw [ite_eq_right small]
    obtain ⟨n, hn, nValue⟩ := scale_fraction_value mul r 10#u64 0#u64
    obtain ⟨m, hm, mValue⟩ := ratio_words_value d
    obtain ⟨q, t, run, value, rest⟩ :=
      TranscendentalIntervalDivide.restoring_correct
        (TranscendentalIntervalDivideWords.integerWords contracts) comparison combine n m
        (by change 0 < wordsValue m.val; rw [mValue]; omega)
    change wordsValue n.val = wordsValue q.val * wordsValue m.val + wordsValue t.val at value
    change wordsValue t.val < wordsValue m.val at rest
    rw [nValue, mValue, show (10#u64).val = 10 from rfl, show (0#u64).val = 0 from rfl, Nat.add_zero] at value
    rw [mValue] at rest
    have digit : wordsValue q.val < 10 := by
      by_contra notDigit
      have high := Nat.mul_le_mul_right d.val (Nat.le_of_not_gt notDigit)
      have low := Nat.mul_lt_mul_of_pos_right bound (show 0 < 10 by decide)
      omega
    obtain ⟨word, readWord, wordValue⟩ := low_word q (by decide) (digit.trans (by decide))
    obtain ⟨lo, hi, readLo, readHi, restValue⟩ := two_words t
    obtain ⟨high, shift, pack⟩ := pack_words lo hi
    refine ⟨word, core.convert.num.FromU128U64.from lo ||| high, ?_, by rwa [← wordValue], ?_, ?_⟩
    · simp only [hn, hm, run, readWord, readLo, readHi, shift, Std.bind_ok, Std.uncurry_apply_pair]
    · rwa [pack, ← restValue]
    · rw [pack, ← restValue, Nat.mul_comm d.val word.val, ← wordValue, Nat.mul_comm 10 r.val]
      exact value

theorem divide_loop_correct (contracts : AggregateDecimalDownshiftSpec.Contracts)
    (comparison : SignedSumAccumulatorSpec.Comparison)
    (combine : TranscendentalIntervalKernelSpec.Combine radix_carry.combine_equal_width.byOp)
    (lo hi : U64) (a : Slice U64) (low processed written : List U64)
    (back : ReverseWrite.Cursor U64 → ReverseWrite.Cursor U64) (r : Array U64 2#usize)
    (source : a.val = low ++ processed) (width : written.length = processed.length)
    (used : wordsValue processed = wordsValue written * (lo.val + radix * hi.val) + wordsValue r.val)
    (small : wordsValue r.val < lo.val + radix * hi.val)
    (restore : ∀ (z : ReverseWrite.Cursor U64) (tail : List U64), z.slice.val = tail ++ processed →
      (back z).slice.val = tail ++ written) :
    ∃ r' z, divide_ratio_loop ⟨a, processed.length⟩ back lo hi r = ok (r', z) ∧
      wordsValue a.val = wordsValue z.slice.val * (lo.val + radix * hi.val) + wordsValue r'.val ∧
      wordsValue r'.val < lo.val + radix * hi.val ∧ z.slice.val.length = a.val.length := by
  induction low using List.reverseRecOn generalizing processed written back r with
  | nil =>
    simp only [List.nil_append] at source
    subst processed
    have restored := restore ⟨a, a.val.length⟩ [] (by simp)
    simp only [List.nil_append] at restored
    refine ⟨r, back ⟨a, a.val.length⟩, ?_, ?_⟩
    · rw [divide_ratio_loop, loop.eq_1]
      simp only [divide_ratio_loop.body, WordDivisionTraversal.stop, Std.uncurry_apply_pair, Std.bind_ok]
    · rw [restored]
      exact ⟨used, small, width⟩
  | append_singleton low word ih =>
    simp only [List.append_assoc, List.singleton_append] at source
    obtain ⟨r0, r1, readR0, readR1, rValue⟩ := two_words r
    let d := lo.val + radix * hi.val
    let numerator := Array.make 3#usize [word, r0, r1]
    let divisor := Array.make 2#usize [lo, hi]
    have dValue : wordsValue divisor.val = d := by
      simp [divisor, d, Array.make_val, words_cons, words_nil]
    have nValue : wordsValue numerator.val = word.val + radix * wordsValue r.val := by
      simp [numerator, Array.make_val, words_cons, words_nil, rValue]
    obtain ⟨q, r', run, value, small'⟩ :=
      TranscendentalIntervalDivide.restoring_correct
        (TranscendentalIntervalDivideWords.integerWords contracts) comparison combine numerator divisor
        (by change 0 < wordsValue divisor.val; rw [dValue]; omega)
    change wordsValue numerator.val = wordsValue q.val * wordsValue divisor.val + wordsValue r'.val at value
    change wordsValue r'.val < wordsValue divisor.val at small'
    rw [nValue, dValue] at value
    rw [dValue] at small'
    have qBound : wordsValue q.val < radix := by
      by_contra notSmall
      have lower := Nat.mul_le_mul_right d (Nat.le_of_not_gt notSmall)
      have upper : word.val + radix * wordsValue r.val < radix * d := by
        calc
          _ < radix + radix * wordsValue r.val := Nat.add_lt_add_right (U64.lt_succ_max word) _
          _ = radix * (wordsValue r.val + 1) := by ring
          _ ≤ radix * d := Nat.mul_le_mul_left _ small
      omega
    obtain ⟨digit, readDigit, digitValue⟩ := low_word q (by decide) qBound
    have used' : wordsValue (word :: processed) =
        wordsValue (digit :: written) * d + wordsValue r'.val := by
      rw [words_cons, words_cons, used, ← digitValue]
      change word.val + radix * (wordsValue written * d + wordsValue r.val) = _
      calc
        _ = (radix * wordsValue written) * d + (word.val + radix * wordsValue r.val) := by ring
        _ = _ := by rw [value]; ring
    obtain ⟨rem, z, go, final⟩ := ih (word :: processed) (digit :: written)
      (fun cursor => back (update processed.length cursor (some digit))) r'
      source (by simp [width]) used' small' (by
        intro cursor tail eq
        have keep : (update processed.length cursor (some digit)).slice.val =
            (tail ++ [digit]) ++ processed := by
          rw [WordDivisionTraversal.write cursor tail processed word digit eq,
            List.append_assoc, List.singleton_append]
        simpa only [List.append_assoc, List.singleton_append] using restore _ _ keep)
    refine ⟨rem, z, ?_, final⟩
    rw [divide_ratio_loop, loop.eq_1]
    simp only [divide_ratio_loop.body, WordDivisionTraversal.step a low processed word source,
      Std.uncurry_apply_pair, Std.bind_ok, readR0, readR1,
      show Array.make 3#usize [word, r0, r1] = numerator from rfl,
      show Array.make 2#usize [lo, hi] = divisor from rfl, run, readDigit]
    exact go

theorem divide_correct (p : MeanQuotientRunSpec.Premises) (contracts : AggregateDecimalDownshiftSpec.Contracts)
    (comparison : SignedSumAccumulatorSpec.Comparison)
    (combine : TranscendentalIntervalKernelSpec.Combine radix_carry.combine_equal_width.byOp)
    (v : Buffer) {n : core.num.nonzero.NonZero U128 core.num.niche_types.NonZeroU128Inner} {d : U128}
    (get : core.num.nonzero.NonZero.get U128.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU128Inner n = ok d)
    (positive : 0 < d.val) :
    ∃ r w, divide_ratio v n = ok (r, w) ∧ wordsValue v.val = wordsValue w.val * d.val + r.val ∧
      r.val < d.val ∧ w.val.length ≤ v.val.length := by
  obtain ⟨words, split, value⟩ := ratio_words_value d
  obtain ⟨lo, hi, readLo, readHi, splitValue⟩ := two_words words
  rw [value] at splitValue
  unfold divide_ratio
  simp only [get, split, readLo, readHi, Std.bind_ok]
  by_cases narrow : hi = 0#u64
  · have lowEq : d.val = lo.val := by simpa [narrow] using splitValue
    have lowPos : 0 < lo.val := by omega
    obtain ⟨small, new, getSmall⟩ := p.nonzero.wrap lo (Nat.ne_of_gt lowPos)
    obtain ⟨w, rem, start⟩ := MeanQuotient.start_positive contracts v.slice lo lowPos
    have run := MeanQuotientRun.divide_run_from_start p.buffer getSmall start
    refine ⟨core.convert.num.FromU128U64.from rem, w, ?_, ?_, ?_, start.width⟩
    · simp only [narrow, ite_true, new, core.option.Option.expect, ofOption, Std.bind_ok, run,
        Std.uncurry_apply_pair, Std.lift]
    · rw [core.convert.num.FromU128U64.from_val_eq, lowEq]
      exact start.value
    · rw [core.convert.num.FromU128U64.from_val_eq, lowEq]
      exact start.bound
  · have zero : wordsValue (Array.repeat 2#usize 0#u64).val = 0 := by
      simp
    obtain ⟨rem, z, walk, relation, bound, len⟩ :=
      divide_loop_correct contracts comparison combine lo hi v.slice v.val [] []
      (fun cursor => cursor) (Array.repeat 2#usize 0#u64) (by rw [List.append_nil]; rfl) rfl
        (by simp [words_nil]) (by rw [zero, ← splitValue]; exact positive) (fun _ _ eq => eq)
    rw [← splitValue] at relation bound
    obtain ⟨used, usedRun, trimmed⟩ := AggregateDecimalDownshift.used_correct contracts z.slice
    obtain ⟨w, trim, taken⟩ := p.buffer.truncate ⟨z.slice⟩ used
    obtain ⟨r0, r1, readR0, readR1, rValue⟩ := two_words rem
    obtain ⟨high, shift, pack⟩ := pack_words r0 r1
    have quotient : wordsValue w.val = wordsValue z.slice.val := by
      rw [taken]
      exact trimmed.value
    have count : w.val.length ≤ v.val.length := by
      rw [taken, List.length_take]
      exact (Nat.min_le_right _ _).trans len.le
    refine ⟨core.convert.num.FromU128U64.from r0 ||| high, w, ?_, ?_, ?_, count⟩
    · change divide_ratio_loop ⟨v.slice, 0⟩ (fun cursor => cursor) lo hi (Array.repeat 2#usize 0#u64) =
        ok (rem, z) at walk
      have sliceEq : alloc.vec.Vec.deref (⟨z.slice⟩ : Buffer) = z.slice := by
        rw [Slice.eq_iff]
        simp only [alloc.vec.Vec.deref, Slice.from_val]
        rfl
      simp only [narrow, ite_false, alloc.vec.Vec.deref_mut, core.slice.Slice.iter_mut, Std.lift,
        Std.bind_ok, Std.uncurry_apply_pair, walk, sliceEq, usedRun, trim, readR0, readR1, shift]
    · rw [quotient, pack, ← rValue]
      exact relation
    · rwa [pack, ← rValue]

inductive Steps (d : U128) : Nat → Buffer → U128 → Buffer → U128 → Prop
  | zero (w : Buffer) (r : U128) : Steps d 0 w r w r
  | succ {k w r digit rest next v t}
      (divide : ratio_digit r d = ok (digit, rest))
      (append : append_stream_digit w digit = ok next)
      (tail : Steps d k next rest v t) :
      Steps d (k + 1) w r v t

private theorem steps_append {d i w r v t} (steps : Steps d i w r v t)
    {digit rest next} (divide : ratio_digit t d = ok (digit, rest))
    (append : append_stream_digit v digit = ok next) :
    Steps d (i + 1) w r next rest := by
  induction steps with
  | zero => exact .succ divide append (.zero next rest)
  | succ first grow _ ih => exact .succ first grow (ih divide append)

theorem expand (contracts : AggregateDecimalDownshiftSpec.Contracts)
    (comparison : SignedSumAccumulatorSpec.Comparison)
    (combine : TranscendentalIntervalKernelSpec.Combine radix_carry.combine_equal_width.byOp)
    (mul : AggregateDigitStreamSpec.Premise) (w : Buffer) (r d : U128) (i : Nat)
    (remainderLt : r.val < d.val)
    (room : i ≠ 0 → w.val.length + AggregateDecimalExpansionSpec.blocks i < Usize.max) :
    ∃ v t, Steps d i w r v t ∧ t.val < d.val ∧
      (wordsValue w.val * d.val + r.val) * 10 ^ i = wordsValue v.val * d.val + t.val ∧
      v.val.length ≤ w.val.length + AggregateDecimalExpansionSpec.blocks i := by
  let blocks := AggregateDecimalExpansionSpec.blocks
  induction i with
  | zero =>
    exact ⟨w, r, .zero w r, remainderLt, by simp, by simp [AggregateDecimalExpansionSpec.blocks]⟩
  | succ i ih =>
    have blocksStep : blocks i ≤ blocks (i + 1) := by
      simp [blocks, AggregateDecimalExpansionSpec.blocks]
      omega
    have limit : w.val.length + blocks (i + 1) < Usize.max := room (Nat.succ_ne_zero i)
    have previousLimit : w.val.length + blocks i < Usize.max := by omega
    obtain ⟨v, t, steps, bound, value, width⟩ := ih fun _ => previousLimit
    obtain ⟨x, s, divide, digitBound, nextRemainder, digitValue⟩ :=
      digit_correct contracts comparison combine mul t d bound
    have nextValue : (wordsValue w.val * d.val + r.val) * 10 ^ (i + 1) =
        (10 * wordsValue v.val + x.val) * d.val + s.val := by
      rw [pow_succ, ← Nat.mul_assoc, value]
      calc
        _ = 10 * wordsValue v.val * d.val + 10 * t.val := by ring
        _ = _ := by rw [digitValue]; ring
    have pos : 0 < d.val := by omega
    have nextFits : 10 * wordsValue v.val + x.val < radix ^ (w.val.length + blocks (i + 1)) := by
      calc
        _ ≤ (wordsValue w.val * d.val + r.val) * 10 ^ (i + 1) / d.val :=
          (Nat.le_div_iff_mul_le pos).2 (by rw [nextValue]; exact Nat.le_add_right _ _)
        _ < _ := (Nat.div_lt_iff_lt_mul pos).2
          (AggregateDecimalExpansion.scaled_numerator_lt w r.val d.val (i + 1) remainderLt)
    obtain ⟨u, append, value, size⟩ :=
      AggregateDigitStream.append_correct mul v x (width.trans_lt previousLimit) digitBound
    refine ⟨u, s, steps_append steps divide append, nextRemainder, by rwa [value], ?_⟩
    rw [size]
    split
    · exact width.trans (Nat.add_le_add_left blocksStep _)
    · rename_i grows
      exact lt_of_not_ge fun longer => grows (nextFits.trans_le (Nat.pow_le_pow_right (by decide) longer))

theorem loop_unfold (range : core.ops.range.Range I128) (w : Buffer) (r d : U128) :
    prepare_radicand_loop range w r d = (do
      let step ← prepare_radicand_loop.body d range w r
      match step with
        | cont (range1, w1, r1) => prepare_radicand_loop range1 w1 r1 d
        | done result => ok result) := by
  unfold prepare_radicand_loop
  rw [loop.eq_1]
  congr 1
  funext step
  rcases step with ⟨range1, w1, r1⟩ | result <;> rfl

theorem loop_run {d : U128} (b : I128) :
    ∀ {k : Nat} {w : Buffer} {r : U128} {v : Buffer} {t : U128},
      Steps d k w r v t →
      ∀ a : I128, b.val - a.val = k → prepare_radicand_loop ⟨a, b⟩ w r d = ok (v, t) := by
  intro k w r v t steps
  induction steps with
  | zero w r =>
    intro a gap
    rw [loop_unfold]
    unfold prepare_radicand_loop.body
    have stop := next_none a b (by omega)
    simp only [stop, Std.bind_ok, Std.uncurry_apply_pair]
  | @succ k w r x s u v t run grow _ ih =>
    intro a gap
    obtain ⟨a', next, value⟩ := next_some a b (by omega)
    rw [loop_unfold]
    unfold prepare_radicand_loop.body
    simp only [next, Std.bind_ok, run, grow, Std.uncurry_apply_pair]
    exact ih a' (by omega)

end Feelite.SampleRatioDigits
