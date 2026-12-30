import ScalarRewrites
import IntegerProjectionDiscard
import IntegerProjectionExactValue

namespace Feelite.IntegerProjectionProofs

open Aeneas Aeneas.Std Result
open IntegerProjectionSpec IntegerProjectionPremises
open NumberMultiply (radix)
open feelite_decnum
open feelite_decnum.fixed_index (IntegerParity)

private def classifyParity (n : Nat) : IntegerParity := if n % 2 = 0 then .Even else .Odd

private theorem parity_spec (x : FixedExactDecimal) (n : Nat)
    (h : exactValue x = (signedMagnitude x.negative n : ℚ)) :
    requiredIntegerParity x = classifyParity n := by
  have hpar : signedMagnitude x.negative n % 2 = 0 ↔ n % 2 = 0 := by
    cases x.negative <;> simp only [signedMagnitude, Bool.false_eq_true, ite_false, ite_true] <;>
      omega
  simp [requiredIntegerParity, classifyParity, h, hpar]

private theorem word_parity (w : U64) :
    (if w &&& 1#u64 != 0#u64 then Result.ok IntegerParity.Odd else .ok .Even) =
      .ok (classifyParity w.val) := by
  have hval : (w &&& 1#u64).val = w.val % 2 := by
    change (w.bv &&& (1 : BitVec 64)).toNat = w.bv.toNat % 2
    rw [BitVec.toNat_and, show (1 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
  have htest : (w &&& 1#u64 != 0#u64) = true ↔ ¬ w.val % 2 = 0 := by
    rw [bne_iff_ne]
    apply not_congr
    exact (UScalar.eq_equiv (w &&& 1#u64) 0#u64).trans (by rw [hval]; rfl)
  unfold classifyParity
  by_cases hm : w.val % 2 = 0
  · rw [ite_eq_left hm, ite_eq_right (mt htest.1 (not_not_intro hm))]
  · rw [ite_eq_right hm, ite_eq_left (htest.2 hm)]

theorem integerParity_holds : Feelite.IntegerProjectionFinalStatementTypes.integerParity := by
  intro c first x
  obtain ⟨op, run, exp, _, value, empty, width, _⟩ := operand_correct c x
  change (do
    let r ← operand x
    fixed_index.integer_parity r) = .ok (requiredIntegerParity x)
  rw [run, bind_tc_ok]
  unfold fixed_index.integer_parity fixed_exact.normalized.ExactDecimalRef.parts
  simp only [Std.bind_ok, Std.uncurry_apply_pair, exp]
  rw [first op.coefficient, Std.bind_ok]
  cases words : op.coefficient.val with
  | nil =>
    have zero := empty.mp (by simp [words])
    simp [requiredIntegerParity, exact_zero x zero]
  | cons low rest =>
    have nonzero : coefficientValue x.coefficient ≠ 0 := by
      intro zero
      simpa [words] using empty.mpr zero
    simp only [List.getElem?_cons_zero, Std.lift, Std.bind_ok]
    by_cases negative : x.exponent.val < 0
    · have order : core.cmp.impls.OrdI64.cmp x.exponent 0#i64 = .lt := by
        change compare x.exponent.val 0 = .lt
        exact Int.compare_eq_lt.mpr negative
      rw [order]
      let drop := core.num.U64.wrapping_sub 0#u64 (IScalar.hcast .U64 x.exponent)
      have dropVal : drop.val = x.exponent.val.natAbs :=
        ScalarRewrites.negative_cast_magnitude x.exponent negative
      obtain ⟨o, returned, fraction, whole⟩ := strip_fraction_correct c op.coefficient drop
        width (by rwa [value])
      change Std.bind (fixed_index.strip_fraction op.coefficient drop) _ = _
      rw [returned, Std.bind_ok]
      cases o with
      | none =>
        have notDivisible := fraction.mp rfl
        rw [value, dropVal] at notDivisible
        have noninteger := mt (den_negative_exponent x negative).mp notDivisible
        simp [requiredIntegerParity, noninteger]
      | some y =>
        have divisible : coefficientValue x.coefficient % 10 ^ x.exponent.val.natAbs = 0 := by
          have modzero := not_not.mp (mt fraction.mpr (by simp))
          simpa only [value, dropVal] using modzero
        have lowVal := (whole y rfl).1
        rw [value, dropVal] at lowVal
        dsimp only
        rw [word_parity, lowVal, parity_spec _ _ (exact_divisible x negative divisible)]
        have evenRadix : 2 ∣ radix := by decide
        simp only [classifyParity, Nat.mod_mod_of_dvd _ evenRadix]
    · have nonnegative : 0 ≤ x.exponent.val := by omega
      rw [parity_spec _ _ (exact_nonnegative_exponent x nonnegative)]
      by_cases zero : x.exponent.val = 0
      · have order : core.cmp.impls.OrdI64.cmp x.exponent 0#i64 = .eq := by
          change compare x.exponent.val 0 = .eq
          rw [zero]
          rfl
        have parity : coefficientValue x.coefficient % 2 = low.val % 2 := by
          rw [← value, words]
          change (low.val + 18446744073709551616 * wordsValue rest) % 2 = low.val % 2
          omega
        rw [order, zero, Int.toNat_zero, pow_zero, Nat.mul_one]
        dsimp only
        rw [word_parity]
        simp only [classifyParity, parity]
      · have order : core.cmp.impls.OrdI64.cmp x.exponent 0#i64 = .gt := by
          change compare x.exponent.val 0 = .gt
          exact Int.compare_eq_gt.mpr (by omega)
        obtain ⟨e, exponent⟩ := Nat.exists_eq_succ_of_ne_zero
          (show x.exponent.val.toNat ≠ 0 by omega)
        rw [order, classifyParity, exponent, pow_succ]
        have even : (coefficientValue x.coefficient * (10 ^ e * 10)) % 2 = 0 := by
          rw [← Nat.mul_assoc]
          omega
        rw [ite_eq_left even]

end Feelite.IntegerProjectionProofs

#check Feelite.IntegerProjectionProofs.integerParity_holds
#print axioms Feelite.IntegerProjectionProofs.integerParity_holds
