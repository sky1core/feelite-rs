import SampleVarianceMomentSpec

namespace Feelite.SampleVarianceMoment

open SampleVarianceMomentSpec
open DivisionCorePremises (radix)

private theorem fold_bounds (ys : List Int) (m : Nat)
    (hy : ∀ y ∈ ys, y.natAbs ≤ m) (st : Int × Int) (hs : 0 ≤ st.2) :
    let acc := ys.foldl (fun s y => (s.1 + y, s.2 + y ^ 2)) st
    acc.1.natAbs ≤ st.1.natAbs + ys.length * m ∧
      0 ≤ acc.2 ∧ acc.2.natAbs ≤ st.2.natAbs + ys.length * m ^ 2 := by
  induction ys generalizing st with
  | nil => simp [hs]
  | cons y ys ih =>
    have head := hy y (by simp)
    have tail : ∀ z ∈ ys, z.natAbs ≤ m := fun z hz => hy z (List.mem_cons_of_mem y hz)
    have square : (y ^ 2).natAbs ≤ m ^ 2 := by
      rw [Int.natAbs_pow]
      exact Nat.pow_le_pow_left head 2
    have step := ih tail (st.1 + y, st.2 + y ^ 2) (add_nonneg hs (sq_nonneg y))
    simp only [List.foldl_cons, List.length_cons, Nat.succ_mul]
    refine ⟨step.1.trans ?_, step.2.1, step.2.2.trans ?_⟩
    · have triangle := Int.natAbs_add_le st.1 y
      omega
    · have triangle := Int.natAbs_add_le st.2 (y ^ 2)
      omega

theorem bounds : BoundsStatement := by
  intro ys n w hlen hn hy
  have radixPos : 0 < radix := by decide
  have hfold : (folded ys).1.natAbs ≤ ys.length * radix ^ w ∧
      0 ≤ (folded ys).2 ∧ (folded ys).2.natAbs ≤ ys.length * (radix ^ w) ^ 2 := by
    simpa only [folded, Int.natAbs_zero, Nat.zero_add] using
      fold_bounds ys (radix ^ w) (fun y h => (hy y h).le) (0, 0) (Int.le_refl 0)
  have sumBound : (folded ys).1.natAbs < radix ^ (w + 1) := calc
    _ ≤ ys.length * radix ^ w := hfold.1
    _ ≤ n * radix ^ w := Nat.mul_le_mul_right _ hlen
    _ < radix * radix ^ w := Nat.mul_lt_mul_of_pos_right hn (Nat.pow_pos radixPos)
    _ = radix ^ (w + 1) := (pow_succ' radix w).symm
  have squareBound : (folded ys).2.natAbs < radix ^ (2 * w + 1) := calc
    _ ≤ ys.length * (radix ^ w) ^ 2 := hfold.2.2
    _ ≤ n * (radix ^ w) ^ 2 := Nat.mul_le_mul_right _ hlen
    _ = n * radix ^ (2 * w) := by rw [← pow_mul, Nat.mul_comm w 2]
    _ < radix * radix ^ (2 * w) := Nat.mul_lt_mul_of_pos_right hn (Nat.pow_pos radixPos)
    _ = radix ^ (2 * w + 1) := (pow_succ' radix (2 * w)).symm
  have leftBound : ((n : Int) * (folded ys).2).natAbs < radix ^ (2 * w + 2) := calc
    _ = n * (folded ys).2.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ radix * (folded ys).2.natAbs := Nat.mul_le_mul_right _ hn.le
    _ < radix * radix ^ (2 * w + 1) := Nat.mul_lt_mul_of_pos_left squareBound radixPos
    _ = radix ^ (2 * w + 2) := (pow_succ' radix (2 * w + 1)).symm
  have rightBound : ((folded ys).1 ^ 2).natAbs < radix ^ (2 * w + 2) := by
    rw [Int.natAbs_pow, show 2 * w + 2 = (w + 1) * 2 by omega, pow_mul]
    exact Nat.pow_lt_pow_left sumBound (by decide)
  have resultLe : (difference n (folded ys)).toNat ≤ ((n : Int) * (folded ys).2).natAbs := by
    unfold difference
    exact (Int.toNat_le_toNat (sub_le_self _ (sq_nonneg _))).trans (by omega)
  exact ⟨sumBound, ⟨hfold.2.1, squareBound⟩, leftBound, rightBound, resultLe.trans_lt leftBound⟩

end Feelite.SampleVarianceMoment
