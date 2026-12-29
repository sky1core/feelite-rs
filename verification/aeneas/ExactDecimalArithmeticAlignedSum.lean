import ExactDecimalArithmeticArithmetic

namespace Feelite.ExactDecimalArithmeticProof

open Aeneas Aeneas.Std Result
open ExactDecimalArithmeticSpec ExactDecimalArithmeticPremises
open feelite_decnum
open fixed_exact.normalized
open feelite_decnum.ArrayU648.Insts
  (Feelite_decnumFixed_exactNormalizedWorkspace.combine
   Feelite_decnumFixed_exactNormalizedWorkspace.normalize)

private theorem finish (c : Contracts) (a b : Scratch) (sub neg : Bool) (e : I128) (sum : Int)
    (lo : -(2 ^ 64 : Int) ≤ e.val) (hi : e.val ≤ 2 ^ 64)
    (bound : let n := combined (wordsValue a.val) (wordsValue b.val) sub
      0 ≤ n ∧ n < (radix ^ 8 : Nat))
    (sign : signed (combined (wordsValue a.val) (wordsValue b.val) sub).toNat neg = sum) :
    Computes (do
      let w ← Feelite_decnumFixed_exactNormalizedWorkspace.combine a b (radix_carry.LimbOp.ofSub sub)
      Feelite_decnumFixed_exactNormalizedWorkspace.normalize w e neg) (decimalValue sum e.val) := by
  obtain ⟨w, hw, hv⟩ := combine_correct c a b sub bound
  obtain ⟨r, hr, hc, width⟩ := normalize_correct c w e neg lo hi
  rw [← hv, Int.toNat_natCast] at sign
  rw [sign] at hc
  exact ⟨r, by rw [hw, Std.bind_ok]; exact hr, hc, width⟩

theorem aligned_sum (c : Contracts) (a b : Scratch) (an bn : Bool) (e : I128)
    (lo : -(2 ^ 64 : Int) ≤ e.val) (hi : e.val ≤ 2 ^ 64)
    (bound : wordsValue a.val + wordsValue b.val < radix ^ 8) :
    Computes
      (if an = bn then do
        let w ← Feelite_decnumFixed_exactNormalizedWorkspace.combine a b .Add
        Feelite_decnumFixed_exactNormalizedWorkspace.normalize w e an
      else do
        let s ← Std.lift (Array.to_slice a)
        let t ← Std.lift (Array.to_slice b)
        let o ← payload.compare_equal_width core.cmp.OrdU64 s t
        match o with
        | Ordering.lt =>
          let w ← Feelite_decnumFixed_exactNormalizedWorkspace.combine b a .Subtract
          Feelite_decnumFixed_exactNormalizedWorkspace.normalize w e bn
        | Ordering.eq =>
          let w ← Feelite_decnumFixed_exactNormalizedWorkspace.combine a b .Subtract
          Feelite_decnumFixed_exactNormalizedWorkspace.normalize w e an
        | Ordering.gt =>
          let w ← Feelite_decnumFixed_exactNormalizedWorkspace.combine a b .Subtract
          Feelite_decnumFixed_exactNormalizedWorkspace.normalize w e an)
      (decimalValue (signed (wordsValue a.val) an) e.val +
        decimalValue (signed (wordsValue b.val) bn) e.val) := by
  have add (x y : Int) :
      decimalValue x e.val + decimalValue y e.val = decimalValue (x + y) e.val := by
    simp only [decimalValue, Int.cast_add, add_mul]
  rw [add]
  by_cases same : an = bn
  · rw [ite_eq_left same]
    subst bn
    apply finish c a b false an e _ lo hi
    · simp only [combined, Bool.false_eq_true, ↓reduceIte]
      omega
    · cases an <;> simp [combined, signed] <;> omega
  · rw [ite_eq_right same]
    have left : a.to_slice.val.length = 8 := by rw [slice_array_val]; exact a.property
    have right : b.to_slice.val.length = 8 := by rw [slice_array_val]; exact b.property
    simp only [Std.lift, Std.bind_ok, compare_correct c _ _ left right, slice_array_val]
    cases hc : compare (wordsValue a.val) (wordsValue b.val) with
    | lt =>
      have lt := Nat.compare_eq_lt.mp hc
      apply finish c b a true bn e _ lo hi
      · simp only [combined, ↓reduceIte]
        omega
      · cases an <;> cases bn <;> simp_all only [not_true_eq_false, combined, signed,
          Bool.false_eq_true, ↓reduceIte] <;> omega
    | eq =>
      have eq := Nat.compare_eq_eq.mp hc
      have cancel : signed (wordsValue a.val) an + signed (wordsValue b.val) bn = 0 := by
        cases an <;> cases bn <;> simp_all [signed]
      rw [cancel]
      apply finish c a b true an e 0 lo hi
      · simp [combined, eq, ExactDecimalArithmeticCanonical.Words.radix]
      · simp [combined, eq, signed]
    | gt =>
      have gt := Nat.compare_eq_gt.mp hc
      apply finish c a b true an e _ lo hi
      · simp only [combined, ↓reduceIte]
        omega
      · cases an <;> cases bn <;> simp_all only [not_true_eq_false, combined, signed,
          Bool.false_eq_true, ↓reduceIte] <;> omega

end Feelite.ExactDecimalArithmeticProof
