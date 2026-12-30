import ScalarRewrites
import IntegerProjectionDiscard
import IntegerProjectionExactValue

namespace Feelite.IntegerProjectionProofs

open Aeneas Aeneas.Std Result
open IntegerProjectionSpec IntegerProjectionPremises
open NumberMultiply (radix)
open feelite_decnum
open feelite_decnum.fixed_index (FixedI64)

private def classifyI64 (n : Int) : FixedI64 :=
  if h : -(2 ^ 63 : Int) ≤ n ∧ n < (2 ^ 63 : Int) then
    .Integer (I64.ofIntCore n h)
  else .Range

private theorem classify_exact {x : FixedExactDecimal} {n : Int}
    (h : exactValue x = (n : ℚ)) : requiredFixedI64 x = classifyI64 n := by
  simp [requiredFixedI64, classifyI64, h]

private theorem classify_outside (neg : Bool) (n : Nat) (h : 2^63 < n) :
    classifyI64 (signedMagnitude neg n) = .Range := by
  cases neg <;> unfold classifyI64 <;> apply dite_eq_right <;>
    simp only [signedMagnitude, Bool.false_eq_true, ite_false, ite_true] <;> omega

private def finishI64 (value : U64) (negative : Bool) : Result FixedI64 := do
  let limit ←
    if negative then 1#u64 <<< 63#i32
    else ok (IScalar.hcast .U64 core.num.I64.MAX)
  if value > limit then ok .Range
  else
    if negative then
      let i3 ← 1#u64 <<< 63#i32
      if value = i3 then ok (.Integer core.num.I64.MIN)
      else
        let i5 ← -. (UScalar.hcast .I64 value)
        ok (.Integer i5)
    else ok (.Integer (UScalar.hcast .I64 value))

private theorem cast_i64 (v : U64) (h : v.val < 2^63) :
    (UScalar.hcast .I64 v).val = (v.val : Int) := by
  have hh := UScalar.hcast_inBounds_spec .I64 v (by scalar_tac)
  simpa only [Std.lift, WP.spec_ok] using hh

private theorem finishI64_correct (v : U64) (negative : Bool) :
    finishI64 v negative = ok (classifyI64 (signedMagnitude negative v.val)) := by
  unfold finishI64
  have hshift : ((1#u64) <<< (63#i32) : Result U64) = .ok 9223372036854775808#u64 := by rfl
  cases negative with
  | false =>
    change Std.bind (.ok (IScalar.hcast .U64 core.num.I64.MAX)) _ = _
    have hlimit : IScalar.hcast .U64 core.num.I64.MAX = 9223372036854775807#u64 := rfl
    rw [hlimit, Std.bind_ok]
    simp only [Bool.false_eq_true, ite_false]
    change (if 9223372036854775807#u64 < v then ok FixedI64.Range
      else ok (FixedI64.Integer (UScalar.hcast .I64 v))) = _
    change _ = ok (classifyI64 (v.val : Int))
    by_cases h : v.val < 2^63
    · have hc : ¬ 9223372036854775807#u64 < v := by
        change ¬ 9223372036854775807 < v.val
        omega
      have hfit : -(2^63 : Int) ≤ (v.val : Int) ∧ (v.val : Int) < (2^63 : Int) := by omega
      rw [ite_eq_right hc, classifyI64, dite_eq_left hfit]
      congr 2
      exact IScalar.val_eq_imp _ _ ((cast_i64 v h).trans (I64.ofInt_val_eq hfit).symm)
    · have hc : 9223372036854775807#u64 < v := by
        change 9223372036854775807 < v.val
        omega
      rw [ite_eq_left hc, classifyI64, dite_eq_right (by omega)]
  | true =>
    change Std.bind ((1#u64) <<< (63#i32) : Result U64) _ = _
    rw [hshift, Std.bind_ok]
    change (if 9223372036854775808#u64 < v then ok FixedI64.Range else _) =
      .ok (classifyI64 (-(v.val : Int)))
    by_cases h : 2^63 < v.val
    · rw [ite_eq_left (show 9223372036854775808#u64 < v from h), classifyI64,
        dite_eq_right (by omega)]
    · rw [ite_eq_right (show ¬ 9223372036854775808#u64 < v from h)]
      have hfit : -(2^63 : Int) ≤ -(v.val : Int) ∧ -(v.val : Int) < (2^63 : Int) := by omega
      rw [classifyI64, dite_eq_left hfit]
      simp only [ite_true, Std.bind_ok]
      by_cases hb : v = 9223372036854775808#u64
      · rw [ite_eq_left hb]
        congr 2
        apply IScalar.val_eq_imp
        rw [I64.ofInt_val_eq hfit, hb]
        rfl
      · rw [ite_eq_right hb]
        let iv := UScalar.hcast .I64 v
        have hbv : v.val ≠ 2^63 := fun eq => hb ((UScalar.eq_equiv _ _).2 eq)
        have hvlt : v.val < 2^63 := by omega
        have hiv : iv.val = (v.val : Int) := cast_i64 v hvlt
        have hn : iv ≠ IScalar.min .I64 := by
          intro he
          scalar_tac
        obtain ⟨r, hr, hrv⟩ := ok_of_spec (IScalar.neg_step iv hn)
        change Std.bind (IScalar.neg iv) _ = _
        rw [hr, Std.bind_ok]
        congr 2
        apply IScalar.val_eq_imp
        rw [I64.ofInt_val_eq hfit, hrv, hiv]

theorem fixedI64_holds : Feelite.IntegerProjectionFinalStatementTypes.fixedI64 := by
  intro c x
  obtain ⟨op, run, exp, sign, value, empty, width, wide⟩ := operand_correct c x
  change (do
    let r ← operand x
    fixed_index.fixed_i64 r) = .ok (requiredFixedI64 x)
  rw [run, bind_tc_ok]
  unfold fixed_index.fixed_i64 fixed_exact.normalized.ExactDecimalRef.parts core.slice.Slice.is_empty
  simp only [Std.bind_ok, Std.uncurry_apply_pair, exp, sign]
  by_cases zero : coefficientValue x.coefficient = 0
  · have z : op.coefficient.length = 0 := empty.mpr zero
    rw [ite_eq_left (by simp [z]), classify_exact (n := 0) (by simpa using exact_zero x zero)]
    rfl
  · have nz : op.coefficient.length ≠ 0 := fun eq => zero (empty.mp eq)
    rw [ite_eq_right (by simp [nz])]
    by_cases negative : x.exponent < 0#i64
    · rw [ite_eq_left negative]
      let drop := core.num.U64.wrapping_sub 0#u64 (IScalar.hcast .U64 x.exponent)
      have dropVal : drop.val = x.exponent.val.natAbs :=
        ScalarRewrites.negative_cast_magnitude x.exponent negative
      obtain ⟨o, ho, frac, whole⟩ := strip_fraction_correct c op.coefficient drop
        width (by rwa [value])
      simp only [Std.lift, Std.bind_ok]
      change Std.bind (fixed_index.strip_fraction op.coefficient drop) _ = _
      rw [ho, Std.bind_ok]
      cases o with
      | none =>
        have noninteger := frac.mp rfl
        rw [value, dropVal] at noninteger
        have hden : (exactValue x).den ≠ 1 :=
          mt (den_negative_exponent x negative).mp noninteger
        simp [requiredFixedI64, hden]
      | some y =>
        have exactDiv : coefficientValue x.coefficient % 10 ^ x.exponent.val.natAbs = 0 := by
          have modzero := not_not.mp (mt frac.mpr (by simp))
          simpa only [value, dropVal] using modzero
        obtain ⟨low, fits⟩ := whole y rfl
        rw [value, dropVal] at low fits
        rw [classify_exact (exact_divisible x negative exactDiv)]
        cases hfit : y.fits_word
        · have overflow : radix ≤ coefficientValue x.coefficient / 10 ^ x.exponent.val.natAbs :=
            Nat.le_of_not_gt (mt fits.mpr (by simp [hfit]))
          simp only [hfit, Bool.false_eq_true, ite_false]
          rw [classify_outside _ _ (by change 18446744073709551616 ≤ _ at overflow; omega)]
        · have small := fits.mp hfit
          rw [Nat.mod_eq_of_lt small] at low
          simp only [hfit, ite_true]
          change finishI64 y.low x.negative = _
          rw [finishI64_correct, low]
    · rw [ite_eq_right negative]
      have nonnegative : 0 ≤ x.exponent.val := by
        change ¬ x.exponent.val < 0 at negative
        omega
      rw [classify_exact (exact_nonnegative_exponent x nonnegative)]
      by_cases one : op.coefficient.len = 1#usize
      · have oneVal : op.coefficient.val.length = 1 := congrArg UScalar.val one
        have shape : ∃ w, op.coefficient.val = [w] := by
          generalize op.coefficient.val = xs at oneVal ⊢
          obtain _ | ⟨w, _ | ⟨z, zs⟩⟩ := xs <;> simp_all
        obtain ⟨word, words⟩ := shape
        have index : Slice.index_usize op.coefficient 0#usize = .ok word := by
          simp [Slice.index_usize, Slice.getElem?_Usize_eq, words]
        have wordVal : word.val = coefficientValue x.coefficient := by
          simpa [words, wordsValue] using value
        simp only [one, bne_self_eq_false, Bool.false_eq_true, ite_false,
          index, Std.bind_ok]
        by_cases expZero : x.exponent = 0#i64
        · simp only [expZero, Std.lift, Std.bind_ok]
          change finishI64 word x.negative = _
          rw [finishI64_correct, wordVal]
          simp only [show (0#i64).val.toNat = 0 from rfl, Nat.pow_zero, Nat.mul_one]
        · have expPos : 1 ≤ x.exponent.val := by
            have valNe : x.exponent.val ≠ 0 := fun eq =>
              expZero (IScalar.val_eq_imp _ _ eq)
            omega
          have hpos : 1#i64 ≤ x.exponent := expPos
          by_cases near : x.exponent ≤ 18#i64
          · let e := IScalar.hcast .U32 x.exponent
            have ev : e.val = x.exponent.val.toNat := by
              have hc := IScalar.hcast_inBounds_spec .U32 x.exponent (by scalar_tac)
              simp only [Std.lift, WP.spec_ok] at hc
              change (e.val : Int) = x.exponent.val at hc
              omega
            obtain ⟨factor, fact, fv⟩ := small_power10_correct e (by
              rw [ev]
              change x.exponent.val ≤ 18 at near
              omega)
            have scale := U64.checked_mul_bv_spec word factor
            split
            · exact (expZero (by assumption)).elim
            · rw [ite_eq_left hpos, ite_eq_left near]
              simp only [Std.lift, Std.bind_ok]
              rw [fact, Std.bind_ok]
              cases mul : U64.checked_mul word factor with
              | none =>
                rw [mul] at scale
                change U64.max < word.val * factor.val at scale
                rw [wordVal, fv, ev] at scale
                exact congrArg Result.ok (classify_outside _ _ (by
                  rw [U64.max_eq] at scale
                  omega)).symm
              | some scaled =>
                rw [mul] at scale
                obtain ⟨_, scaledVal, _⟩ := scale
                change finishI64 scaled x.negative = _
                rw [finishI64_correct, scaledVal, wordVal, fv, ev]
          · have hlarge : 19 ≤ x.exponent.val.toNat := by
              change ¬ x.exponent.val ≤ 18 at near
              omega
            have hPow := Nat.pow_le_pow_right (show 0 < (10 : Nat) by decide) hlarge
            have mult := Nat.mul_le_mul_right (10 ^ x.exponent.val.toNat)
              (show 1 ≤ coefficientValue x.coefficient by omega)
            change (match x.exponent with | 0#iscalar => _ | _ => _) = _
            split
            · exact (expZero (by assumption)).elim
            · simp only [hpos, near, ite_true, ite_false]
              rw [classify_outside _ _ (by omega)]
      · have many : 1 < op.coefficient.val.length := by
          have ne1 : op.coefficient.val.length ≠ 1 :=
            fun h => one ((UScalar.eq_equiv _ _).mpr h)
          have ne0 : op.coefficient.val.length ≠ 0 := nz
          omega
        have bigger := wide many
        have mult := Nat.mul_le_mul_right (coefficientValue x.coefficient)
          (show 1 ≤ (10 : Nat) ^ x.exponent.val.toNat from Nat.pow_pos (by decide))
        have large : 2^63 < coefficientValue x.coefficient * 10 ^ x.exponent.val.toNat := by
          change 18446744073709551616 ≤ coefficientValue x.coefficient at bigger
          rw [Nat.one_mul, Nat.mul_comm] at mult
          omega
        simp only [bne_iff_ne]
        rw [ite_eq_left one]
        rw [classify_outside _ _ large]

#check Feelite.IntegerProjectionProofs.fixedI64_holds
#print axioms Feelite.IntegerProjectionProofs.fixedI64_holds

end Feelite.IntegerProjectionProofs
