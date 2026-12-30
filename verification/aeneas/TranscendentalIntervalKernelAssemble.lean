import TranscendentalIntervalKernelBoundary
import TranscendentalIntervalKernelFinal
import ExpZero
import TranscendentalIntervalKernelReduce
import TranscendentalIntervalKernelExp
import TranscendentalIntervalBasic
import TranscendentalIntervalScale
import TranscendentalIntervalDivideWords
import TranscendentalIntervalRoundCases
import RoundedIntervalValue
import TranscendentalIntervalTimes
import TranscendentalInputCopy
import DivisionNormalize

namespace Feelite.TranscendentalIntervalKernelAssemble

open Aeneas Aeneas.Std
open DivisionSpec (FixedExactDecimal coefficientValue exactValue decimalValue)
open DivisionProof (is_zero_correct exactValue_zero_iff decimalValue_eq checked)
open TranscendentalIntervalKernelFinal (Outcome ticks limit)
open TranscendentalIntervalKernelCore (mag Scaled Ln10 Reduced)
open TranscendentalIntervalKernelMath (NI U)
open TranscendentalIntervalKernelSpec (V toNI halfEven halfEven_le_div_add_two)
open ExpLogKernelInputs
open feelite_decnum
open feelite_decnum.fixed_exp_log

private theorem scaled_input_correct (p : TranscendentalIntervalKernelFinal.Premises) (x : FixedExactDecimal)
    (w : TranscendentalIntervalKernelSpec.W7) (hw : V w = coefficientValue x.coefficient)
    (hm : mag (coefficientValue x.coefficient) x.exponent.val < 100) :
    ∃ i, scaled_input w (TranscendentalInputSpec.widened x.exponent) = .ok i ∧
      Scaled (coefficientValue x.coefficient) x.exponent.val (toNI i) :=
  ExpLogKernelInputs.scaled_input_correct p.drop p.align x w hw hm

private theorem negative_below_limit {m : ℝ} (hm : 0 ≤ m) (s : ℕ) :
    Real.exp (-m) * 10 ^ s < limit s := by
  have h : Real.exp (-m) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hm)
  calc
    Real.exp (-m) * 10 ^ s ≤ (10 : ℝ) ^ s := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (10 : ℝ) ^ s)
    _ < limit s := ExpZero.unit_below_limit s

private theorem padRounded (p : RoundedIntervalStore.Premises) (stored : FixedExactDecimal)
    (scale : I32) (j : ℕ) (hs0 : 0 ≤ scale.val) (hs38 : scale.val ≤ 38)
    (coeff : coefficientValue stored.coefficient = j)
    (exponent : stored.exponent.val = (if j = 0 then 0 else -scale.val))
    (sign : stored.negative = false) :
    ∃ y, fixed_exact.normalized.FixedExactDecimal.without_padding stored = .ok y ∧
      exactValue y = decimalValue j (-scale.val) := by
  obtain ⟨y, hrun, hvalue⟩ := RoundedIntervalValue.withoutPaddingValue p stored
    (by rw [exponent]; split <;> omega) (by rw [exponent]; split <;> omega)
  refine ⟨y, hrun, hvalue.trans ?_⟩
  have storedValue := RoundedIntervalStore.stored_value stored j scale false coeff exponent
    (sign.trans (Bool.and_false _).symm)
  simpa only [Bool.false_eq_true, ite_false] using storedValue

theorem sound_of_separated (p : TranscendentalIntervalKernelFinal.Premises)
    (padding : DecimalPadding.RemovesZeros coefficientValue decimal_factors.Uint256.remove_decimal_padding)
    (sep : TranscendentalIntervalKernelFinal.Separated) :
    ∀ (x : FixedExactDecimal) (s : DecimalScale), s.val ≤ 38 → TranscendentalIntervalKernelFinal.Outcome x s := by
  intro x s hs
  let c := coefficientValue x.coefficient
  let e := x.exponent.val
  by_cases hz : c = 0
  · exact ExpZero.outcome x s hz
  unfold Outcome decimal_exp
  rw [is_zero_correct, Std.bind_ok]
  have hz' : coefficientValue x.coefficient ≠ 0 := hz
  have hx0 := mt (exactValue_zero_iff x).mp hz'
  obtain ⟨cmp, hrun, hcmp⟩ :=
    TranscendentalIntervalGuard.guardOfReading p.mulAdd (TranscendentalIntervalGuard.compareFour_of_comparison p.comparison)
      p.firstMut p.absDiff (fun it start _ => p.align.rPosition it start) x hz'
  have hguard : (cmp ≥ 0#i8) ↔ 100 ≤ mag c e := hcmp.trans (guard_cast c e)
  have hmag : 0 ≤ mag c e := by unfold mag; positivity
  simp only [decide_eq_false hz', Bool.false_eq_true, ite_false, hrun, Std.bind_ok]
  by_cases hg : cmp ≥ 0#i8
  · have hlarge := TranscendentalIntervalKernelPipe.large (hguard.mp hg) hs
    rw [ite_eq_left hg]
    cases hn : x.negative
    · have ht : ticks x s.val = Real.exp (mag c e) * 10 ^ s.val := by
        simp only [ticks, exactValue_cast, hn, Bool.false_eq_true, ite_false, c, e]
      exact ⟨.Err .MagnitudeOverflow, rfl, trivial, ht ▸ hlarge.1⟩
    · have ht : ticks x s.val = Real.exp (-mag c e) * 10 ^ s.val := by
        simp only [ticks, exactValue_cast, hn, ite_true, c, e]
      obtain ⟨y, hy, hv⟩ := from_u64_value 0#u64
      have hyv : exactValue y = 0 := hv
      simp only [ite_true, hy, Std.bind_ok]
      refine ⟨.Ok y, rfl, ht ▸ negative_below_limit hmag s.val, 0, ?_,
        ht ▸ hlarge.2, fun h => (hx0 h).elim⟩
      rw [hyv, decimalValue_eq]
      simp
  rw [ite_eq_right hg]
  have hm := lt_of_not_ge (mt hguard.mpr hg)
  obtain ⟨w, hw, hwv⟩ := TranscendentalInput.coefficient_correct x
  obtain ⟨i, hi, hscaled⟩ := scaled_input_correct p x w hwv hm
  obtain ⟨scale, hscaleRun, hscale⟩ := p.scaleOf s
  obtain ⟨l, hl, hln⟩ := ln10_correct
  obtain ⟨hlpos, hlo, hio, hil⟩ := TranscendentalIntervalKernelPipe.reduce_ready hscaled hm hln
  have reduceOps : TranscendentalIntervalKernelReduce.ReduceOps :=
    ⟨TranscendentalIntervalBasic.minus p.combine, TranscendentalIntervalBasic.compare p.comparison, p.isGe⟩
  obtain ⟨k, a, b, decade, hreduce, hdec, hsteps, ha, hb, hstop⟩ :=
    TranscendentalIntervalKernelReduce.reduce_loop reduceOps i l hlpos hlo hil
  have hred : Reduced (toNI i) (toNI l) k (V a) (V b) := ⟨hsteps, ha, hb, hstop⟩
  obtain ⟨hk, hab, hbU, hbig, hpos, hneg⟩ :=
    TranscendentalIntervalKernelPipe.after_reduction hscaled hm hln hred hs
  have seriesOps : TranscendentalIntervalKernelExp.SeriesOps :=
    ⟨TranscendentalIntervalBasic.add p.combine, TranscendentalIntervalBasic.mulWord p.mulAdd, TranscendentalIntervalBasic.plus p.combine,
      TranscendentalIntervalBasic.dividedByWord p.divideWord, TranscendentalIntervalTimes.times p.drop p.multiply⟩
  have hs0 : 0 ≤ scale.val := by omega
  have hs38 : scale.val ≤ 38 := by omega
  have hlimit : (38 + scale.val).toNat = 38 + s.val := by omega
  simp only [hw, Std.bind_ok, Std.lift, convert_exponent, hi, DecimalScale.get, hscaleRun,
    hl, hreduce]
  change ∃ r, (if x.negative then _ else _) = Result.ok r ∧ _
  cases hn : x.negative
  · have ht : ticks x s.val = Real.exp (mag c e) * 10 ^ s.val := by
      simp only [ticks, exactValue_cast, hn, Bool.false_eq_true, ite_false, c, e]
    simp only [Bool.false_eq_true, ite_false]
    by_cases h38 : decade ≥ 38#i128
    · simp only [ite_eq_left h38]
      have h38' : 38 ≤ k := by change 38 ≤ decade.val at h38; omega
      exact ⟨.Err .MagnitudeOverflow, rfl, trivial, ht ▸ hbig h38'⟩
    simp only [ite_eq_right h38]
    have h37 : k ≤ 37 := by change ¬ (38 ≤ decade.val) at h38; omega
    obtain ⟨mantissa, hmant, hmv⟩ :=
      TranscendentalIntervalKernelExp.exp_reduced_correct seriesOps ⟨a, b⟩ hab hbU
    have hdlo : -64 ≤ decade.val := by omega
    have hdhi : decade.val ≤ 60 := by omega
    have hplaces : (100 - decade.val - scale.val).toNat = 100 - k - s.val := by omega
    have round := TranscendentalIntervalRoundCases.roundExpCases p.drop p.align p.comparison
      mantissa.lo decade scale true hs0 hs38 hdlo hdhi
    have hloV := congrArg NI.lo hmv
    change V mantissa.lo = _ at hloV
    dsimp only [toNI] at hloV
    simp only [hplaces, hlimit, hloV, true_and] at round
    simp only [hmant, Std.bind_ok, not_false_eq_true, decide_true]
    change ∃ r, round_exp mantissa.lo decade scale true = .ok r ∧ _
    obtain ⟨hoverflow, hvalue⟩ := hpos h37
    by_cases h : 10 ^ (38 + s.val) ≤
        TranscendentalIntervalKernelSpec.halfEven (TranscendentalIntervalKernelMath.expReduced ⟨V a, V b⟩ 128).lo (10 ^ (100 - k - s.val))
    · exact ⟨.Err .MagnitudeOverflow, round.1 (by trivial) h, trivial, ht ▸ hoverflow h⟩
    · obtain ⟨hloFit, hhiFit, herr, hclose⟩ := hvalue h
      let j := halfEven (TranscendentalIntervalKernelMath.expReduced ⟨V a, V b⟩ 128).lo (10 ^ (100 - k - s.val))
      have hjhi : j ≤ (TranscendentalIntervalKernelMath.expReduced ⟨V a, V b⟩ 128).lo / (10 ^ (100 - k - s.val)) + 2 :=
        halfEven_le_div_add_two _ _
      obtain ⟨stored, coeff, exponent, sign, hrun⟩ := round.2 h (hjhi.trans_lt hhiFit)
      obtain ⟨y, hyrun, hjValue⟩ := padRounded ⟨padding, p.absDiff, p.fromU32⟩
        stored scale j hs0 hs38 coeff exponent sign
      have hyRun : round_exp mantissa.lo decade scale true = .ok (.Ok y) := by
        rw [hrun, hyrun, Std.bind_ok]
      refine ⟨.Ok y, hyRun, ?_, j, ?_, ht ▸ herr j hloFit hjhi, fun hz => (hx0 hz).elim⟩
      · rw [ht]
        exact sep c e s.val (DivisionCorePremises.coefficientValue_lt x.coefficient) hs hclose
      · rwa [hscale] at hjValue
  · have ht : ticks x s.val = Real.exp (-mag c e) * 10 ^ s.val := by
      simp only [ticks, exactValue_cast, hn, ite_true, c, e]
    obtain ⟨mantissa, hmant, hmv⟩ :=
      TranscendentalIntervalKernelExp.exp_reduced_correct seriesOps ⟨a, b⟩ hab hbU
    obtain ⟨hmlo, hmhi, hdivlo, hdivhi, hloFit, hhiFit, herr⟩ := hneg
    let one : Interval := ⟨GRID, GRID⟩
    have hone : toNI one = ⟨U, U⟩ := by
      change (⟨V GRID, V GRID⟩ : NI) = _
      rw [TranscendentalIntervalKernelExp.V_grid]
    obtain ⟨restored, hrestored, hrv⟩ :=
      TranscendentalIntervalDivideWords.dividedBy p.drop p.comparison p.combine p.multiply one mantissa
        (show 0 < (toNI mantissa).lo by rw [hmv]; exact hmlo)
        (show 0 < (toNI mantissa).hi by rw [hmv]; exact hmhi)
        (by rw [hone, hmv]; exact hdivlo) (by rw [hone, hmv]; exact hdivhi)
    rw [hone, hmv] at hrv
    have hsafe : decade.val ≠ IScalar.min .I128 := by
      rw [IScalar.min_IScalarTy_I128_eq, I128.min_eq]
      omega
    obtain ⟨signed, hsignRun, hsign⟩ := checked (HNeg.hNeg.step decade hsafe)
    change signed.val = -decade.val at hsign
    have hdlo : -64 ≤ signed.val := by omega
    have hdhi : signed.val ≤ 60 := by omega
    have hplaces : (100 - signed.val - scale.val).toNat = 100 + k - s.val := by omega
    have round := TranscendentalIntervalRoundCases.roundExpCases p.drop p.align p.comparison
      restored.lo signed scale false hs0 hs38 hdlo hdhi
    have hloV := congrArg NI.lo hrv
    change V restored.lo = _ at hloV
    dsimp only [toNI] at hloV
    simp only [hplaces, hloV, Bool.false_eq_true, false_and, not_false_eq_true] at round
    let inverse := TranscendentalIntervalKernelMath.divBy ⟨U, U⟩ (TranscendentalIntervalKernelMath.expReduced ⟨V a, V b⟩ 128)
    let j := halfEven inverse.lo (10 ^ (100 + k - s.val))
    have hjhi : j ≤ inverse.lo / 10 ^ (100 + k - s.val) + 2 := halfEven_le_div_add_two _ _
    obtain ⟨stored, coeff, exponent, sign, hrun⟩ := round.2 trivial (hjhi.trans_lt hhiFit)
    obtain ⟨y, hyrun, hjValue⟩ := padRounded ⟨padding, p.absDiff, p.fromU32⟩
      stored scale j hs0 hs38 coeff exponent sign
    have hyRun : round_exp restored.lo signed scale false = .ok (.Ok y) := by
      rw [hrun, hyrun, Std.bind_ok]
    have ho : Interval.exact GRID = .ok one := rfl
    simp only [ite_true, hmant, Std.bind_ok, ho, Std.bind_assoc, hrestored, hsignRun,
      not_true_eq_false, decide_false]
    change ∃ r, round_exp restored.lo signed scale false = .ok r ∧ _
    refine ⟨.Ok y, hyRun, ht ▸ negative_below_limit hmag s.val, j, ?_,
      ht ▸ herr j hloFit hjhi, fun hz => (hx0 hz).elim⟩
    rwa [hscale] at hjValue

#print axioms scaled_input_correct
#print axioms sound_of_separated

end Feelite.TranscendentalIntervalKernelAssemble
