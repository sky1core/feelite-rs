import ExactDecimalArithmeticAlignedSum

namespace Feelite.ExactDecimalArithmeticProof

open Aeneas Aeneas.Std Result
open ExactDecimalArithmeticSpec ExactDecimalArithmeticPremises
open feelite_decnum
open fixed_exact.normalized
open ArrayU648.Insts
  (Feelite_decnumFixed_exactNormalizedWorkspace
   Feelite_decnumFixed_exactNormalizedWorkspace.from_words
   Feelite_decnumFixed_exactNormalizedWorkspace.scale)

private theorem aligned_word (c : Contracts) (s : Slice U64) (hs : s.val.length ≤ 4)
    (gap : U32) (small : gap.val ≤ 77) :
    ∃ w, (do
      let a ← Feelite_decnumFixed_exactNormalizedWorkspace.from_words s
      if gap = 0#u32 then ok a else Feelite_decnumFixed_exactNormalizedWorkspace.scale a gap) = .ok w ∧
      wordsValue w.val = wordsValue s.val * 10 ^ gap.val := by
  obtain ⟨a, ha, hwords⟩ := scratch_correct s (by omega)
  simp only [ha, bind_tc_ok]
  by_cases hg : gap = 0#u32
  · subst gap
    exact ⟨a, rfl, by rw [hwords, words_append, words_replicate_zero, Nat.mul_zero, Nat.add_zero]; rw [show (0#u32).val = 0 from rfl, pow_zero, Nat.mul_one]⟩
  · rw [ite_eq_right hg]
    have coeff : wordsValue a.val = wordsValue s.val := by rw [hwords, words_append, words_replicate_zero, Nat.mul_zero, Nat.add_zero]
    have hbound := lt_of_lt_of_le (wordsValue_lt s.val)
      (Nat.pow_le_pow_right ExactDecimalArithmeticCanonical.Words.radix_pos hs)
    have fits : wordsValue a.val * 10 ^ gap.val < radix ^ 8 := by
      rw [coeff]
      have hle := Nat.mul_le_mul hbound.le
        (Nat.pow_le_pow_right (by decide : 0 < 10) small)
      exact hle.trans_lt (by decide)
    obtain ⟨w, hw, hv⟩ := align_correct c a gap fits
    exact ⟨w, hw, by simpa only [coeff] using hv⟩

private theorem scaled_bound (a b : Slice U64) (ha : a.val.length ≤ 4) (hb : b.val.length ≤ 4)
    (k : Nat) (hk : k ≤ 77) :
    wordsValue a.val * 10 ^ k + wordsValue b.val < radix ^ 8 := by
  have hA := (wordsValue_lt a.val).trans_le
    (Nat.pow_le_pow_right ExactDecimalArithmeticCanonical.Words.radix_pos ha)
  have hB := (wordsValue_lt b.val).trans_le
    (Nat.pow_le_pow_right ExactDecimalArithmeticCanonical.Words.radix_pos hb)
  change wordsValue a.val < capacity at hA
  change wordsValue b.val < capacity at hB
  have hm := Nat.mul_le_mul hA.le (Nat.pow_le_pow_right (by decide : 0 < 10) hk)
  have fits : capacity * 10 ^ 77 + capacity < radix ^ 8 := by decide
  omega

theorem small_gap (c : Contracts) (a b : ExactDecimalRef) (gap : U32) (e : I128)
    (ha : a.coefficient.val.length ≤ 4) (hb : b.coefficient.val.length ≤ 4)
    (lo : -(2 ^ 64 : Int) ≤ e.val) (hi : e.val ≤ 2 ^ 64) (small : gap.val ≤ 77) :
    Computes
      (sum Feelite_decnumFixed_exactNormalizedWorkspace a b gap e
        (if a.negative = b.negative then .Add else .Subtract))
      (decimalValue (signed (wordsValue a.coefficient.val) a.negative) (e.val + gap.val) +
        decimalValue (signed (wordsValue b.coefficient.val) b.negative) e.val) := by
  obtain ⟨left, hl, vl⟩ := aligned_word c a.coefficient ha gap small
  obtain ⟨right, hr, vr⟩ := scratch_correct b.coefficient (by omega)
  have rightValue : wordsValue right.val = wordsValue b.coefficient.val := by rw [vr, words_append, words_replicate_zero, Nat.mul_zero, Nat.add_zero]
  have bound : wordsValue left.val + wordsValue right.val < radix ^ 8 := by
    rw [vl, rightValue]
    exact scaled_bound _ _ ha hb _ small
  have hs := aligned_sum c left right a.negative b.negative e lo hi bound
  rw [vl, rightValue, shift_value] at hs
  unfold sum
  have hAligned :
      (do
        let a' ← Feelite_decnumFixed_exactNormalizedWorkspace.from_words a.coefficient
        if gap = 0#u32 then ok a' else Feelite_decnumFixed_exactNormalizedWorkspace.scale a' gap) =
        .ok left := hl
  obtain ⟨a', ha', _⟩ := scratch_correct a.coefficient (by omega)
  simp only [ha', bind_tc_ok] at hAligned
  simp only [ha', Std.bind_ok]
  rw [hAligned, Std.bind_ok, hr, Std.bind_ok]
  by_cases same : a.negative = b.negative
  · simpa only [ite_eq_left same, Std.bind_ok, ↓reduceIte] using hs
  · have cmp := compare_correct c left.to_slice right.to_slice
      (by rw [slice_array_val]; exact left.property) (by rw [slice_array_val]; exact right.property)
    simp only [ite_eq_right same, Std.lift, Std.bind_ok, cmp, slice_array_val] at hs
    simp only [ite_eq_right same, Std.bind_ok, Bool.false_eq_true, ite_false]
    unfold ArrayU648.Insts.Feelite_decnumFixed_exactNormalizedWorkspace.cmp
    simp only [Std.lift, Std.bind_ok]
    change Computes (Std.bind (payload.compare_equal_width core.cmp.OrdU64 left.to_slice right.to_slice) _) _
    rw [cmp, Std.bind_ok, slice_array_val, slice_array_val]
    cases order : compare (wordsValue left.val) (wordsValue right.val) <;>
      simpa only [order, Std.bind_ok, Std.uncurry_apply_pair] using hs

end Feelite.ExactDecimalArithmeticProof
