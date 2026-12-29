import SumSpanRejectionSpec
import DivisionNormalize
import SumDecimalAlignmentShift

namespace Feelite.SumSpanRejection

open SumSpanRejectionSpec
open SumGroupsSpec (subtotalSum)
open SignedSumAccumulatorSpec (value)
open DivisionSpec (decimalValue)

private theorem add_decimal (c h e : Int) :
    decimalValue (c + h) e = decimalValue c e + decimalValue h e := by
  rw [DivisionProof.decimalValue_eq (c + h), DivisionProof.decimalValue_eq c, DivisionProof.decimalValue_eq h, Int.cast_add, add_mul]

private theorem decimal_abs_lower {h : Int} (nonzero : h ≠ 0) (e : Int) :
    (10 : ℚ) ^ e ≤ |decimalValue h e| := by
  have pos : 0 < (10 : ℚ) ^ e := zpow_pos (by decide) e
  have oneLe : (1 : ℚ) ≤ |(h : ℚ)| := by
    exact_mod_cast Int.one_le_abs nonzero
  rw [DivisionProof.decimalValue_eq, abs_mul, abs_of_pos pos]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right oneLe pos.le

theorem lead : LeadStatement := by
  intro small g a tail produced wordsNonempty lengthBound separated tailScaled head rest eq
  injection eq with headEq restEq
  subst head
  subst rest
  have valueEq := produced.2.1.2.1
  cases tail with
  | nil =>
    have nonzero : Coefficient a ≠ 0 := by
      intro zero
      have valueZero : value a = 0 := by
        change decimalValue (Coefficient a) a.exponent.val = 0
        simp [zero, decimalValue]
      exact wordsNonempty (produced.2.1.2.2.1.mp (valueEq.symm.trans valueZero))
    exact ⟨Coefficient a, nonzero, by simp [subtotalSum, value, Coefficient]⟩
  | cons b rest =>
    obtain ⟨h, hNonzero, tailEq⟩ := tailScaled b rest rfl
    have apart := separated b List.mem_cons_self
    have headSmall : |value a| < (10 : ℚ) ^ b.exponent.val := by
      rw [valueEq]
      exact small g b.exponent.val lengthBound apart
    have sumNonzero : value a + subtotalSum (b :: rest) ≠ 0 := by
      intro sumZero
      rw [tailEq] at sumZero
      have canceled : value a = -decimalValue h b.exponent.val :=
        eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using sumZero)
      rw [canceled, abs_neg] at headSmall
      exact (not_lt_of_ge (decimal_abs_lower hNonzero b.exponent.val)) headSmall
    obtain ⟨x, hx, origin⟩ := produced.2.2 wordsNonempty
    have order : a.exponent.val ≤ b.exponent.val := by
      rw [origin]
      have bound := apart x hx
      omega
    let shift := (b.exponent.val - a.exponent.val).toNat
    have shifted : a.exponent.val + (shift : Int) = b.exponent.val := by
      dsimp [shift]
      rw [Int.toNat_of_nonneg (Int.sub_nonneg.mpr order)]
      omega
    have represented :
        decimalValue (Coefficient a + h * 10 ^ shift) a.exponent.val =
          value a + subtotalSum (b :: rest) := by
      change _ = decimalValue (Coefficient a) a.exponent.val + _
      rw [add_decimal, SumDecimalAlignment.exact_value h _ _ shift shifted, tailEq]
    refine ⟨Coefficient a + h * 10 ^ shift, ?_, represented.symm⟩
    intro zero
    apply sumNonzero
    rw [← represented, zero, decimalValue, ite_eq_left rfl]

end Feelite.SumSpanRejection
