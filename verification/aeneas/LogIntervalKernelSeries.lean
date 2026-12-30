import LogIntervalKernelSpec
import TranscendentalIntervalBasic
import TranscendentalIntervalTimes
import TranscendentalIntervalDivideWords
import TranscendentalIntervalKernelExp

namespace Feelite.LogIntervalKernelSeries

open Aeneas Aeneas.Std
open DivisionProof (checked)
open TranscendentalIntervalKernelMath
open TranscendentalIntervalKernelSpec
open TranscendentalIntervalKernelExp (cap_big V_grid)
open LogIntervalKernelMath
open feelite_decnum
open feelite_decnum.fixed_exp_log

private theorem exact_point (a : W7) :
    ∃ r, Interval.exact a = .ok r ∧ toNI r = ⟨V a, V a⟩ :=
  ⟨⟨a, a⟩, rfl, rfl⟩

private theorem exact_zero :
    ∃ r, Interval.exact (Array.repeat 7#usize 0#u64) = .ok r ∧ toNI r = ⟨0, 0⟩ := by
  have hv : V (Array.repeat 7#usize 0#u64) = 0 := by unfold V; decide +kernel
  simpa only [hv] using exact_point (Array.repeat 7#usize 0#u64)

private theorem exact_grid :
    ∃ r, Interval.exact GRID = .ok r ∧ toNI r = ⟨U, U⟩ := by
  simpa only [V_grid] using exact_point GRID

private theorem terms_val : (UScalar.cast .U64 LOG_TERMS).val = 112 := by
  rw [UScalar.cast_val_eq]
  simp [LOG_TERMS]

private abbrev SeriesState := core.ops.range.Range U64 × Interval × Interval

private theorem atanh_loop (discard : AggregateDecimalDownshiftSpec.Contracts)
    (multiply : Multiply fixed_exact.normalized.mul_active)
    (combine : Combine radix_carry.combine_equal_width.byOp)
    (divide : DivideWord div_word.div_word_in_place)
    (z zz zero : Interval) (hzlo : (toNI z).lo ≤ U) (hzhi : (toNI z).hi ≤ U)
    (hzzlo : (toNI zz).lo ≤ U) (hzzhi : (toNI zz).hi ≤ U)
    (hzero : toNI zero = ⟨0, 0⟩) :
    ∃ power sum,
      atanh_twice_loop ⟨0#u64, UScalar.cast .U64 LOG_TERMS⟩ zz z zero = .ok (power, sum) ∧
      toNI power = (arun (toNI z) (toNI zz) 112).1 ∧
      toNI sum = (arun (toNI z) (toNI zz) 112).2 := by
  let inv (st : SeriesState) : Prop :=
    st.1.end.val = 112 ∧ st.1.start.val ≤ 112 ∧
      toNI st.2.1 = (arun (toNI z) (toNI zz) st.1.start.val).1 ∧
      toNI st.2.2 = (arun (toNI z) (toNI zz) st.1.start.val).2
  let post (st : Interval × Interval) : Prop :=
    toNI st.1 = (arun (toNI z) (toNI zz) 112).1 ∧
    toNI st.2 = (arun (toNI z) (toNI zz) 112).2
  have hcap := cap_big
  have hU := U_pos
  have run : atanh_twice_loop ⟨0#u64, UScalar.cast .U64 LOG_TERMS⟩ zz z zero ⦃ post ⦄ := by
    unfold atanh_twice_loop
    apply loop.spec_decr_nat (fun st : SeriesState => 112 - st.1.start.val) inv post
    · rintro ⟨it, power, sum⟩ ⟨hend, hstart, hp, hs⟩
      dsimp only at hend hstart hp hs ⊢
      unfold atanh_twice_loop.body
      by_cases hnext : it.start.val < it.end.val
      · obtain ⟨⟨_, it'⟩, hiter, hopt, hstart', hend'⟩ :=
          checked (core.iter.range.IteratorRange.next_U64_some_spec it hnext)
        rw [hiter, Std.bind_ok, hopt]
        have hi : it.start.val < 112 := by omega
        obtain ⟨twice, htwice, htwiceVal⟩ := checked
          (U64.mul_spec (x := 2#u64) (y := it.start) (by scalar_tac))
        change twice.val = 2 * it.start.val at htwiceVal
        obtain ⟨d, hd, hdVal⟩ := checked
          (U64.add_spec (x := twice) (y := 1#u64) (by scalar_tac))
        change d.val = twice.val + 1 at hdVal
        rw [htwiceVal] at hdVal
        obtain ⟨hplo, hphi, hslo, hshi⟩ := arun_fits hzlo hzhi hzzlo hzzhi it.start.val
        rw [← hp] at hplo hphi
        rw [← hs] at hslo hshi
        obtain ⟨q, hq, hqVal⟩ := TranscendentalIntervalBasic.dividedByWord divide power d (by omega)
          (by change (toNI power).hi + 1 < cap; omega)
        have hqlo : V q.lo ≤ U := by
          show (toNI q).lo ≤ U
          rw [hqVal]
          exact (Nat.div_le_self _ _).trans hplo
        have hqhi : V q.hi ≤ U + 1 := by
          show (toNI q).hi ≤ U + 1
          rw [hqVal]
          exact (up_le _ _).trans (Nat.add_le_add_right ((Nat.div_le_self _ _).trans hphi) 1)
        have hslo' : V sum.lo ≤ 112 * U := hslo.trans (Nat.mul_le_mul_right _ hstart)
        have hshi' : V sum.hi ≤ 112 * (U + 1) := hshi.trans (Nat.mul_le_mul_right _ hstart)
        have hUlarge : 113 ≤ U := by unfold U; decide +kernel
        obtain ⟨sum', hplus, hplusVal⟩ := TranscendentalIntervalBasic.plus combine sum q (by omega) (by omega)
        obtain ⟨power', htimes, htimesVal⟩ := TranscendentalIntervalTimes.times discard multiply power zz
          ((times_lo_le hplo hzzlo).trans_lt (by omega))
          ((times_hi_le hphi hzzhi).trans_lt (by omega))
        show (do
          let twice ← 2#u64 * it.start
          let d ← twice + 1#u64
          let q ← power.divided_by_word d
          let sum' ← sum.plus q
          let power' ← power.times zz
          Result.ok (ControlFlow.cont (it', power', sum'))) ⦃ _ ⦄
        rw [htwice, Std.bind_ok, hd, Std.bind_ok, hq, Std.bind_ok, hplus, Std.bind_ok,
          htimes, Std.bind_ok, WP.spec_ok]
        change (it'.end.val = 112 ∧ it'.start.val ≤ 112 ∧
            toNI power' = (arun (toNI z) (toNI zz) it'.start.val).1 ∧
            toNI sum' = (arun (toNI z) (toNI zz) it'.start.val).2) ∧
          112 - it'.start.val < 112 - it.start.val
        refine ⟨⟨by rw [hend', hend], by omega, ?_, ?_⟩, by omega⟩
        · rw [hstart', htimesVal, hp]
          rfl
        · rw [hstart', hplusVal, hqVal, hdVal, hs, hp]
          rfl
      · obtain ⟨⟨_, _⟩, hiter, hopt, _⟩ :=
          checked (core.iter.range.IteratorRange.next_U64_none_spec it (by omega))
        rw [hiter, Std.bind_ok, hopt]
        show (Result.ok (.done (power, sum)) : Result (ControlFlow SeriesState (Interval × Interval))) ⦃ _ ⦄
        rw [WP.spec_ok]
        have hi : it.start.val = 112 := by omega
        exact ⟨hi ▸ hp, hi ▸ hs⟩
    · exact ⟨terms_val, Nat.zero_le _, rfl, hzero⟩
  obtain ⟨⟨power, sum⟩, hrun, hpost⟩ := checked run
  exact ⟨power, sum, hrun, hpost.1, hpost.2⟩

theorem atanh : LogIntervalKernelSpec.AtanhStatement := by
  intro discard multiply mulAdd combine divide z hzlo hzhi
  have hzlo' : (toNI z).lo ≤ U := hzlo
  have hzhi' : (toNI z).hi ≤ U := hzhi
  have hcap := cap_big
  have hUlarge : 113 ≤ U := by unfold U; decide +kernel
  obtain ⟨zz, hzz, hzzVal⟩ := TranscendentalIntervalTimes.times discard multiply z z
    ((times_lo_le hzlo' hzlo').trans_lt (by omega))
    ((times_hi_le hzhi' hzhi').trans_lt (by omega))
  have hzzlo : (toNI zz).lo ≤ U := hzzVal ▸ times_lo_le hzlo' hzlo'
  have hzzhi : (toNI zz).hi ≤ U := hzzVal ▸ times_hi_le hzhi' hzhi'
  obtain ⟨zero, hzero, hzeroVal⟩ := exact_zero
  obtain ⟨power, sum, hloop, hp, hs⟩ :=
    atanh_loop discard multiply combine divide z zz zero hzlo' hzhi' hzzlo hzzhi hzeroVal
  obtain ⟨_, hphi, hslo, hshi⟩ := arun_fits hzlo' hzhi' hzzlo hzzhi 112
  rw [← hp] at hphi
  rw [← hs] at hslo hshi
  change V power.hi ≤ U at hphi
  change V sum.lo ≤ 112 * U at hslo
  change V sum.hi ≤ 112 * (U + 1) at hshi
  obtain ⟨tail, htail, htailVal⟩ := TranscendentalIntervalBasic.mulWord mulAdd power.hi 2#u64
    (by change V power.hi * 2 < cap; omega)
  change V tail = V power.hi * 2 at htailVal
  obtain ⟨hi, hhi, hhiVal⟩ := TranscendentalIntervalBasic.add combine sum.hi tail (by omega)
  obtain ⟨r, hr, hrVal⟩ := TranscendentalIntervalBasic.timesWord mulAdd { sum with hi := hi } 2#u64
    (by change V sum.lo * 2 < cap; omega) (by change V hi * 2 < cap; omega)
  refine ⟨r, ?_, ?_⟩
  · unfold atanh_twice
    simp only [hzz, hzero, lift, Std.bind_ok, hloop]
    show (do
      let tail ← mul_word power.hi 2#u64
      let hi ← grid_add sum.hi tail
      Interval.times_word { sum with hi := hi } 2#u64) = .ok r
    simp only [htail, hhi, hr, bind_tc_ok]
  · rw [hrVal]
    change mulWord ⟨V sum.lo, V hi⟩ 2 = _
    rw [hhiVal, htailVal, Nat.mul_comm (V power.hi) 2]
    change mulWord ⟨(toNI sum).lo, (toNI sum).hi + 2 * (toNI power).hi⟩ 2 = _
    rw [hs, hp, hzzVal]
    rfl

theorem logMantissa : LogIntervalKernelSpec.LogMantissaStatement := by
  intro discard comparison multiply mulAdd combine divide m hlow hord hwidth hhigh
  have hcap := cap_big
  have hUlarge : 4 ≤ U := by unfold U; decide +kernel
  obtain ⟨one, hone, honeVal⟩ := exact_grid
  have honeLo : V one.lo = U := congrArg NI.lo honeVal
  have honeHi : V one.hi = U := congrArg NI.hi honeVal
  obtain ⟨num, hnum, hnumVal⟩ := TranscendentalIntervalBasic.minus combine m one
  obtain ⟨den, hden, hdenVal⟩ := TranscendentalIntervalBasic.plus combine one m (by omega) (by omega)
  rw [honeVal] at hnumVal hdenVal
  have hdenLo : V den.lo = U + V m.lo := congrArg NI.lo hdenVal
  have hdenHi : V den.hi = U + V m.hi := congrArg NI.hi hdenVal
  have hzEval : divBy (toNI num) (toNI den) = zOf (toNI m) := by
    rw [hnumVal, hdenVal]
    rfl
  obtain ⟨hzLo, hzHiTwice, _⟩ := zOf_bounds (m := toNI m) hlow hord hwidth hhigh
  have hzHi : (zOf (toNI m)).hi ≤ U := by omega
  obtain ⟨z, hz, hzVal⟩ := TranscendentalIntervalDivideWords.dividedBy discard comparison combine multiply num den
    (by omega) (by omega) (by rw [hzEval]; omega) (by rw [hzEval]; omega)
  rw [hzEval] at hzVal
  have hzlo' : V z.lo ≤ U := by
    change (toNI z).lo ≤ U
    rw [hzVal]
    exact hzLo
  have hzhi' : V z.hi ≤ U := by
    change (toNI z).hi ≤ U
    rw [hzVal]
    exact hzHi
  obtain ⟨r, hr, hrVal⟩ := atanh discard multiply mulAdd combine divide z
    hzlo' hzhi'
  refine ⟨r, ?_, ?_⟩
  · unfold log_mantissa
    simp only [hone, hnum, hden, hz, hr, Std.bind_ok]
  · rw [hrVal, hzVal]
    rfl

#print axioms atanh_loop
#print axioms atanh
#print axioms logMantissa

end Feelite.LogIntervalKernelSeries
