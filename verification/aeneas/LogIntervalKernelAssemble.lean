import LogIntervalKernelFinal
import ExpLogKernelInputs
import TranscendentalIntervalBasic

namespace Feelite.LogIntervalKernelAssemble

open Aeneas Aeneas.Std Result
open DivisionSpec (FixedExactDecimal coefficientValue exactValue decimalValue)
open DivisionCorePremises (capacity wordsValue)
open DivisionProof (checked slice_array_val wordsValue_injective)
open TranscendentalIntervalKernelCore (mag)
open TranscendentalIntervalKernelMath (NI U up plus minus mulWord)
open TranscendentalIntervalKernelSpec (W7 V toNI cap halfEven)
open LogIntervalKernelMath (Halved logMantissa)
open LogIntervalKernelSpec (LogMantissaStatement HalveStatement RoundLogStatement)
open LogIntervalKernelPipe
open feelite_decnum feelite_decnum.fixed_exp_log

open ExpLogKernelInputs

private theorem array_eq (a b : W7) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a b =
      .ok (decide (V a = V b)) := by
  have hlen := a.property.trans b.property.symm
  have heq : a.to_slice = b.to_slice ↔ V a = V b := by
    rw [Slice.eq_iff, slice_array_val, slice_array_val]
    exact ⟨congrArg wordsValue, wordsValue_injective hlen⟩
  have hsame : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a b =
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU64 a.to_slice b.to_slice := by
    simp only [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq,
      Array.length_to_slice, slice_array_val]
    simp [Array.length]
  rw [hsame]
  obtain ⟨r, hr, hp⟩ := checked
    (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU64 a.to_slice b.to_slice
      (by intro x y; simp [WP.spec_ok]))
  rw [hr]
  congr 1
  exact Bool.eq_iff_iff.mpr ((hp.trans heq).trans (Iff.of_eq decide_eq_true_eq).symm)

private theorem zero_words : V (Array.repeat 7#usize 0#u64) = 0 := by
  rw [V, Array.repeat_val, DivisionProof.words_replicate_zero]

private theorem ln2_correct : ∃ l, interval_const LN2 = .ok l ∧ Ln2 (toNI l) := by
  have h : LogSeriesBoundsSpec.LogConstants interval_const := LogSeriesBounds.grid_correct
  obtain ⟨l, hr, hlo, hhi, hbelow, habove⟩ := h.2.2.1
  rw [← hlo] at hhi
  change (V l.lo : ℝ) < Real.log 2 * (V GRID : ℝ) at hbelow
  change Real.log 2 * (V GRID : ℝ) < (V l.hi : ℝ) at habove
  rw [TranscendentalIntervalKernelExp.V_grid] at hbelow habove
  exact ⟨l, hr, ⟨hhi, hbelow, habove⟩⟩

private theorem times_word_fits (p : LogIntervalKernelFinal.Premises) (a : Interval) (n : U64)
    (hord : V a.lo ≤ V a.hi) (hfit : (mulWord (toNI a) n.val).hi < cap) :
    ∃ r, a.times_word n = .ok r ∧ toNI r = mulWord (toNI a) n.val := by
  have hhi : V a.hi * n.val < cap := by
    rw [Nat.mul_comm]
    exact hfit
  exact TranscendentalIntervalBasic.timesWord p.mulAdd a n
    ((Nat.mul_le_mul_right _ hord).trans_lt hhi) hhi

private theorem plus_fits (p : LogIntervalKernelFinal.Premises) (a b : Interval)
    (ha : V a.lo ≤ V a.hi) (hb : V b.lo ≤ V b.hi) (hfit : V a.hi + V b.hi < cap) :
    ∃ r, a.plus b = .ok r ∧ toNI r = plus (toNI a) (toNI b) :=
  TranscendentalIntervalBasic.plus p.combine a b ((Nat.add_le_add ha hb).trans_lt hfit) hfit

private structure IntervalFacts (L : ℝ) (s : ℕ) (value : Interval) (negative : Bool) : Prop where
  sign : L = if negative then -|L| else |L|
  low : up (V value.hi) (10 ^ (100 - s)) - 2 ≤ halfEven (V value.lo) (10 ^ (100 - s))
  high : V value.lo / 10 ^ (100 - s) + 2 < capacity
  candidate : ∀ j : ℕ, up (V value.hi) (10 ^ (100 - s)) - 2 ≤ j →
    j ≤ V value.lo / 10 ^ (100 - s) + 2 → |(j : ℝ) - |L| * 10 ^ s| ≤ 2
  zero : V value.hi = 0 → L = 0

private theorem general_interval (p : LogIntervalKernelFinal.Premises) (mantissa : LogMantissaStatement)
    (loop : Interval → W7 → U64 → Result (W7 × W7 × U64)) (halve : HalveStatement loop)
    {c d s : ℕ} {e : ℤ} (hd1 : 1 ≤ d) (hlow : 10 ^ (d - 1) ≤ c) (hupp : c < 10 ^ d)
    (hd : d ≤ 101) (hs : s ≤ 38) (D : I128) (hD : D.val = e + d - 1)
    (habs : D.val.natAbs < 2 ^ 64) (m : Interval)
    (hlo : V m.lo = c * 10 ^ (101 - d)) (hhi : V m.hi = V m.lo) :
    ∃ value negative, (do
      let two ← mul_word GRID 2#u64
      let (a, b, twos) ← loop m two 0#u64
      let l ← log_mantissa ⟨a, b⟩
      let ln2 ← interval_const LN2
      let shifts ← ln2.times_word twos
      let r ← l.plus shifts
      let ln10 ← interval_const LN10
      let k ← core.num.I128.unsigned_abs D
      let base ← ln10.times_word (UScalar.cast .U64 k)
      if D < 0#i128 then
        let v ← base.nonnegative_minus r
        ok (v, decide (D < 0#i128))
      else
        let v ← base.plus r
        ok (v, decide (D < 0#i128)) : Result (Interval × Bool)) = .ok (value, negative) ∧
      IntervalFacts (Real.log (mag c e)) s value negative := by
  obtain ⟨hmlo, hmhi, _, _, _⟩ := mantissa_facts hd1 hlow hupp hd
  have hgridFit : V GRID * (2#u64).val < cap := by
    rw [TranscendentalIntervalKernelExp.V_grid]
    unfold U cap DivisionCorePremises.radix
    decide +kernel
  obtain ⟨two, htwo, htwoV⟩ := TranscendentalIntervalBasic.mulWord p.mulAdd GRID 2#u64 hgridFit
  have htwoU : V two = 2 * U := by
    rw [htwoV, TranscendentalIntervalKernelExp.V_grid, Nat.mul_comm]
    rfl
  obtain ⟨a, b, n, hloop, hhalved, hlt⟩ :=
    halve p.comparison p.isGe p.divideWord m two htwoU hhi (hlo ▸ hmlo) (hlo ▸ hmhi)
  let reduced : Interval := ⟨a, b⟩
  have hred : Halved ⟨c * 10 ^ (101 - d), c * 10 ^ (101 - d)⟩ (toNI reduced) n.val := by
    rw [← hlo]
    exact hhalved
  obtain ⟨l, hl, hlV⟩ := mantissa p.drop p.comparison p.multiply p.mulAdd p.combine p.divideWord
    reduced hred.lo hred.ord hred.width hlt
  obtain ⟨ln2, hln2, hln2V⟩ := ln2_correct
  obtain ⟨ln10, hln10, hln10V⟩ := ln10_correct
  obtain ⟨hn, _, hlOrd, _, _, hrOrd, hrHi, _⟩ :=
    residual_facts hd1 hlow hupp hd hred hlt hln2V
  obtain ⟨hbOrd, hbHi, _, hsign, hlowWin, hhighWin, hcand, hz⟩ :=
    value_facts (e := e) hd1 hlow hupp hd hred hlt hln2V hln10V (hD ▸ habs) hs
  let R := residual (toNI reduced) (toNI ln2) n.val
  let B := mulWord (toNI ln10) (e + d - 1).natAbs
  have hcapR : 233 * U < cap := by unfold U cap DivisionCorePremises.radix; decide +kernel
  have hcapB : 2 ^ 64 * (3 * U) < cap := (Nat.le_add_right _ _).trans_lt fits_cap
  have h2Ord : V ln2.lo ≤ V ln2.hi := by
    exact Nat.le.intro hln2V.hi.symm
  have h2Hi : (mulWord (toNI ln2) n.val).hi ≤ 3 * U :=
    Nat.mul_le_mul hn hln2V.small
  have h3R : 3 * U ≤ 233 * U := Nat.mul_le_mul_right _ (by decide)
  obtain ⟨shifts, hshifts, hshiftsV⟩ := times_word_fits p ln2 n h2Ord
    (h2Hi.trans_lt (h3R.trans_lt hcapR))
  have hlOrd' : V l.lo ≤ V l.hi := by
    change (toNI l).lo ≤ (toNI l).hi
    rewrite [hlV]
    exact hlOrd
  have hshiftsOrd : V shifts.lo ≤ V shifts.hi := by
    change (toNI shifts).lo ≤ (toNI shifts).hi
    rw [hshiftsV]
    exact Nat.mul_le_mul_left _ h2Ord
  have hrFit : V l.hi + V shifts.hi < cap := by
    change (plus (toNI l) (toNI shifts)).hi < cap
    rw [hlV, hshiftsV]
    exact hrHi.trans_lt hcapR
  obtain ⟨r, hr, hrV⟩ := plus_fits p l shifts hlOrd' hshiftsOrd hrFit
  have hrV' : toNI r = R := by rw [hrV, hlV, hshiftsV]; rfl
  obtain ⟨k, hk, hkV⟩ := p.unsignedAbs D
  obtain ⟨k64, hk64, hk64V⟩ := checked (UScalar.cast_inBounds_spec .U64 k (by
    rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq, hkV]
    omega))
  have hk64Eq : UScalar.cast .U64 k = k64 := Result.ok_injective hk64
  have hk64Abs : k64.val = (e + d - 1).natAbs := by rw [hk64V, hkV, hD]
  have h10Ord : V ln10.lo ≤ V ln10.hi := Nat.le.intro hln10V.hi.symm
  obtain ⟨base, hbase, hbaseV⟩ := times_word_fits p ln10 k64 h10Ord
    (by rw [hk64Abs]; exact hbHi.trans_lt hcapB)
  have hbV : toNI base = B := by rw [hbaseV, hk64Abs]
  suffices ∃ value, (do
      if D < 0#i128 then
        let v ← base.nonnegative_minus r
        ok (v, decide (D < 0#i128))
      else
        let v ← base.plus r
        ok (v, decide (D < 0#i128)) : Result (Interval × Bool)) = .ok (value, decide (D < 0#i128)) ∧
      toNI value = logValue (toNI reduced) (toNI ln2) (toNI ln10) n.val (e + d - 1) by
    obtain ⟨value, hv, hvV⟩ := this
    refine ⟨value, decide (D < 0#i128), ?_, ?_⟩
    · rw [htwo, Std.bind_ok, hloop, Std.bind_ok]
      change Std.bind (log_mantissa reduced) _ = _
      rw [hl, Std.bind_ok, hln2, Std.bind_ok, hshifts, Std.bind_ok, hr, Std.bind_ok,
        hln10, Std.bind_ok, hk, Std.bind_ok, hk64Eq, hbase, Std.bind_ok]
      exact hv
    · have hvlo := congrArg NI.lo hvV
      have hvhi := congrArg NI.hi hvV
      change V value.lo = _ at hvlo
      change V value.hi = _ at hvhi
      have hsign' : Real.log (mag c e) =
          if decide (D < 0#i128) then -|Real.log (mag c e)| else |Real.log (mag c e)| := by
        change Real.log (mag c e) =
          (if decide (D.val < 0) then -|Real.log (mag c e)| else |Real.log (mag c e)|)
        simpa only [hD, decide_eq_true_eq] using hsign
      exact ⟨hsign', by rwa [hvlo, hvhi], by rwa [hvlo],
        by simpa only [hvlo, hvhi] using hcand, by simpa only [hvhi] using hz⟩
  have hneg : D < 0#i128 ↔ e + d - 1 < 0 := by
    change D.val < 0 ↔ _
    rw [hD]
  by_cases h : D < 0#i128
  · obtain ⟨v, hv, hvV⟩ := TranscendentalIntervalBasic.minus p.combine base r
    exact ⟨v, by simp only [ite_eq_left h, hv, Std.bind_ok],
      by rw [logValue, ite_eq_left (hneg.mp h), hvV, hbV, hrV']⟩
  · have hbOrd' : V base.lo ≤ V base.hi := by
      change (toNI base).lo ≤ (toNI base).hi
      rewrite [hbV]
      exact hbOrd
    have hrOrd' : V r.lo ≤ V r.hi := by
      change (toNI r).lo ≤ (toNI r).hi
      rewrite [hrV']
      exact hrOrd
    have hfit : V base.hi + V r.hi < cap := by
      change (toNI base).hi + (toNI r).hi < cap
      rw [hbV, hrV']
      exact (Nat.add_le_add hbHi hrHi).trans_lt fits_cap
    obtain ⟨v, hv, hvV⟩ := plus_fits p base r hbOrd' hrOrd' hfit
    exact ⟨v, by simp only [ite_eq_right h, hv, Std.bind_ok],
      by rw [logValue, ite_eq_right (mt hneg.mpr h), hvV, hbV, hrV']⟩

private theorem log_interval_correct (p : LogIntervalKernelFinal.Premises)
    (mantissa : LogMantissaStatement)
    (h1 : HalveStatement log_interval_loop1)
    (h2 : HalveStatement log_interval_loop2) (x : FixedExactDecimal) {s : ℕ}
    (hc0 : coefficientValue x.coefficient ≠ 0) (hs : s ≤ 38) :
    ∃ value negative, log_interval x = .ok (value, negative) ∧
      IntervalFacts (Real.log (mag (coefficientValue x.coefficient) x.exponent.val))
        s value negative ∧
      (mag (coefficientValue x.coefficient) x.exponent.val = 1 → V value.hi = 0) := by
  let c := coefficientValue x.coefficient
  let e := x.exponent.val
  obtain ⟨w, hw, hwV⟩ := TranscendentalInput.coefficient_correct x
  change V w = c at hwV
  obtain ⟨d64, hd64, hd1', hlow, hupp⟩ := p.digits x.coefficient hc0
  let d := d64.val.toNat
  have hdInt : (d : ℤ) = d64.val := Int.toNat_of_nonneg (by omega)
  have hd1 : 1 ≤ d := by omega
  have hd78 : d ≤ 78 := digits_bound (DivisionCorePremises.coefficientValue_lt x.coefficient) hlow
  have hd : d ≤ 101 := hd78.trans (by decide)
  obtain ⟨a, D, shift, ha, hD, hshift, hDv, hshiftV, hDabs⟩ :=
    decade_arithmetic x.exponent d64 hd1' (by omega)
  have hDv' : D.val = e + d - 1 := by rw [hdInt]; exact hDv
  have hplaces : (100 + shift.val).toNat = 101 - d := by rw [hshiftV]; omega
  obtain ⟨_, hmBound, _, _, _⟩ := mantissa_facts hd1 hlow hupp hd
  have hcap : 10 * U < cap := by unfold U cap DivisionCorePremises.radix; decide +kernel
  obtain ⟨m, hm, hmlo, hmhi⟩ := TranscendentalIntervalScale.scaleUp p.align w shift
    (by rw [hshiftV]; omega) (by rw [hshiftV]; omega)
    (by rw [hplaces, hwV]; exact hmBound.trans hcap)
  rw [hplaces, hwV] at hmlo
  have hDzero : D = 0#i128 ↔ e + d - 1 = 0 := by
    rw [IScalar.eq_equiv, hDv']
    rfl
  have hone (h : mag c e = 1) : D = 0#i128 ∧ V m.lo = U := by
    obtain ⟨hz, hgrid⟩ := exact_of_one hd1 hlow hupp hd h
    exact ⟨hDzero.mpr hz, hmlo.trans hgrid⟩
  simp only [log_interval, positive_decimal.PositiveDecimal.get, Std.bind_ok, hw,
    Std.lift, hd64, ha, hD, hshift, hm]
  by_cases hd0 : D = 0#i128
  · simp only [ite_eq_left hd0, array_eq, Std.bind_ok, TranscendentalIntervalKernelExp.V_grid, decide_eq_true_eq]
    by_cases hg : V m.lo = U
    · have hg' : V m.hi = U := hmhi.trans hg
      rw [ite_eq_left hg, ite_eq_left hg']
      let z : W7 := Array.repeat 7#usize 0#u64
      have hz : V z = 0 := zero_words
      have heq : mag c e = 1 :=
        one_of_exact hd1 hlow hupp hd (hDzero.mp hd0) (hmlo.symm.trans hg)
      have hlog : Real.log (mag c e) = 0 := by rw [heq, Real.log_one]
      refine ⟨⟨z, z⟩, false, ?_, ⟨?_, ?_, ?_, ?_, fun _ => hlog⟩, fun _ => hz⟩
      · simp only [Interval.exact, Std.bind_ok]
        rfl
      · rw [hlog]; simp
      · change up (V z) _ - 2 ≤ halfEven (V z) _
        simp [hz, up]
      · change V z / _ + 2 < capacity
        rw [hz, Nat.zero_div, Nat.zero_add]
        unfold capacity
        decide +kernel
      · intro j _ hj
        change j ≤ V z / _ + 2 at hj
        simp only [hz, Nat.zero_div, Nat.zero_add] at hj
        change |(j : ℝ) - |Real.log (mag c e)| * 10 ^ s| ≤ 2
        rw [hlog, abs_zero, zero_mul, sub_zero, abs_of_nonneg (Nat.cast_nonneg j)]
        exact_mod_cast hj
    · rw [ite_eq_right hg]
      obtain ⟨v, n, hv, hf⟩ :=
        general_interval p mantissa _ h1 hd1 hlow hupp hd hs D hDv' hDabs m hmlo hmhi
      exact ⟨v, n, hv, hf, fun h => (hg (hone h).2).elim⟩
  · rw [ite_eq_right hd0]
    obtain ⟨v, n, hv, hf⟩ :=
      general_interval p mantissa _ h2 hd1 hlow hupp hd hs D hDv' hDabs m hmlo hmhi
    exact ⟨v, n, hv, hf, fun h => (hd0 (hone h).1).elim⟩

private theorem log_tail (x : FixedExactDecimal) (s : DecimalScale)
    (value : Interval) (negative : Bool) (scale : I32)
    (hscale : DecimalScale.get s = .ok scale)
    (hval : log_interval x = .ok (value, negative)) :
    decimal_log x s =
      (if V value.hi = 0 then fixed_exact.normalized.FixedExactDecimal.from_u64 0#u64
      else do
        let discarded ← discarded_places 0#i128 scale
        let rounded ← rounded_lower value.lo discarded
        let stored ← store_rounded_interval rounded scale negative
        fixed_exact.normalized.FixedExactDecimal.without_padding stored) := by
  unfold decimal_log
  rw [hscale, Std.bind_ok, hval, Std.bind_ok]
  change Std.bind (core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 value.hi
    (Array.repeat 7#usize 0#u64)) _ = _
  rw [array_eq, Std.bind_ok, zero_words]
  simp only [decide_eq_true_eq]

theorem log_one (p : LogIntervalKernelFinal.Premises)
    (mantissa : LogIntervalKernelSpec.LogMantissaStatement)
    (h1 : LogIntervalKernelSpec.HalveStatement fixed_exp_log.log_interval_loop1)
    (h2 : LogIntervalKernelSpec.HalveStatement fixed_exp_log.log_interval_loop2)
    (x : FixedExactDecimal) (s : DecimalScale) (hc : coefficientValue x.coefficient ≠ 0)
    (hn : x.negative = false) (hs : s.val ≤ 38) (one : exactValue x = 1) :
    ∃ y, decimal_log x s = .ok y ∧ exactValue y = 0 := by
  obtain ⟨value, negative, hval, _, hone⟩ := log_interval_correct p mantissa h1 h2 x hc hs
  have hx : ((exactValue x : ℚ) : ℝ) = mag (coefficientValue x.coefficient) x.exponent.val := by
    simp only [exactValue_cast, hn, Bool.false_eq_true, ite_false]
  have hz : V value.hi = 0 := by
    apply hone
    rw [← hx, one, Rat.cast_one]
  obtain ⟨scale, hscale, _⟩ := p.scaleOf s
  obtain ⟨y, hy, hy0⟩ := from_u64_value 0#u64
  refine ⟨y, ?_, hy0⟩
  rwa [log_tail x s value negative scale (by rw [DecimalScale.get, hscale]) hval, ite_eq_left hz]

theorem sound_of_parts (p : LogIntervalKernelFinal.Premises)
    (mantissa : LogIntervalKernelSpec.LogMantissaStatement)
    (h1 : LogIntervalKernelSpec.HalveStatement fixed_exp_log.log_interval_loop1)
    (h2 : LogIntervalKernelSpec.HalveStatement fixed_exp_log.log_interval_loop2)
    (round : LogIntervalKernelSpec.RoundLogStatement) :
    ∀ (x : FixedExactDecimal) (s : DecimalScale),
      coefficientValue x.coefficient ≠ 0 → x.negative = false → s.val ≤ 38 →
      LogIntervalKernelFinal.Outcome x s := by
  intro x s hc hn hs
  let L := Real.log (mag (coefficientValue x.coefficient) x.exponent.val)
  have hx : ((exactValue x : ℚ) : ℝ) = mag (coefficientValue x.coefficient) x.exponent.val := by
    simp only [exactValue_cast, hn, Bool.false_eq_true, ite_false]
  have ht : LogIntervalKernelFinal.ticks x s.val = L * 10 ^ s.val := by
    unfold LogIntervalKernelFinal.ticks
    rw [hx]
  obtain ⟨value, negative, hval, hf, hone⟩ := log_interval_correct p mantissa h1 h2 x hc hs
  change IntervalFacts L s.val value negative at hf
  have hone' (h : exactValue x = 1) : V value.hi = 0 := by
    apply hone
    rw [← hx, h, Rat.cast_one]
  obtain ⟨scale, hscale, hsV⟩ := p.scaleOf s
  have hs0 : 0 ≤ scale.val := by omega
  have hs38 : scale.val ≤ 38 := by omega
  have hp : (100 - scale.val).toNat = 100 - s.val := by omega
  have hrun := log_tail x s value negative scale (by rw [DecimalScale.get, hscale]) hval
  unfold LogIntervalKernelFinal.Outcome
  rw [hrun]
  by_cases hz : V value.hi = 0
  · have ht0 : LogIntervalKernelFinal.ticks x s.val = 0 := by rw [ht, hf.zero hz, zero_mul]
    obtain ⟨y, hy, hy0⟩ := from_u64_value 0#u64
    rw [ite_eq_left hz]
    refine ⟨y, hy, 0, ?_, ?_, by simp, by simp, fun _ => rfl⟩
    · rw [DivisionProof.decimalValue_eq]
      simpa using hy0
    · simp [ht0]
  · rw [ite_eq_right hz]
    let j := halfEven (V value.lo) (10 ^ (100 - s.val))
    have hjhi : j ≤ V value.lo / 10 ^ (100 - s.val) + 2 :=
      TranscendentalIntervalKernelSpec.halfEven_le_div_add_two _ _
    obtain ⟨y, hy, hyv⟩ := round p.drop ⟨p.padding, p.absDiff, p.fromU32⟩ value scale negative hs0 hs38
      (by rw [hp]; exact hjhi.trans_lt hf.high)
    rw [hp] at hyv
    have herr := hf.candidate j hf.low hjhi
    have hsign := hf.sign
    have hpow : (0 : ℝ) ≤ (10 : ℝ) ^ s.val := by positivity
    have hsneg : -scale.val = -(s.val : ℤ) := congrArg Neg.neg hsV
    rw [hsneg] at hyv
    refine ⟨y, hy, _, hyv, ?_, ?_, ?_, fun h => (hz (hone' h)).elim⟩
    · rw [ht]
      cases negative
      · have hmul : L * 10 ^ s.val = |L| * 10 ^ s.val := congrArg (· * 10 ^ s.val) hsign
        simpa only [Bool.false_eq_true, ite_false, Int.cast_natCast, hmul] using herr
      · have hmul : L * 10 ^ s.val = -(|L| * 10 ^ s.val) := by
          have hs' : L = -|L| := hsign
          exact (congrArg (· * 10 ^ s.val) hs').trans (neg_mul _ _)
        simp only [ite_true, Int.cast_neg, Int.cast_natCast, hmul]
        have hdiff (a b : ℝ) : -a - -b = -(a - b) := by ring
        rw [hdiff, abs_neg]
        exact herr
    · cases negative
      · exact fun _ => Int.natCast_nonneg j
      · intro h
        have hl : L ≤ 0 := (show L = -|L| from hsign).trans_le (neg_nonpos.mpr (abs_nonneg L))
        exact (not_lt_of_ge (ht ▸ mul_nonpos_of_nonpos_of_nonneg hl hpow) h).elim
    · cases negative
      · intro h
        have hl : 0 ≤ L := (show L = |L| from hsign).symm ▸ abs_nonneg L
        exact (not_lt_of_ge (ht ▸ mul_nonneg hl hpow) h).elim
      · exact fun _ => neg_nonpos.mpr (Int.natCast_nonneg j)

#print axioms array_eq
#print axioms general_interval
#print axioms log_interval_correct
#print axioms log_one
#print axioms sound_of_parts

end Feelite.LogIntervalKernelAssemble
