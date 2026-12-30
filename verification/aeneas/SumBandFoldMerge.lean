import SumBandFoldSpec
import SignedSumAccumulatorProof

namespace Feelite.SumBandFold

open Aeneas Aeneas.Std
open SumBandFoldSpec
open SignedSumAccumulatorSpec (canonical signed)

private theorem cap_fits {i : Nat} (hi : i < 2 ^ 20) : cap i < Usize.max := by
  rcases Usize.bounds_eq with h | h
  · rw [h, U32.max_eq, cap]
    omega
  · rw [h, U64.max_eq, cap]
    omega

theorem merge : MergeStatement := by
  intro size growth contracts i a x v p work hi valid ahead plan scratch
  have sorted : a.words.val = [] ∨ a.exponent.val ≤ v.exponent.val := by
    rw [plan.view.exponent]
    exact ahead.imp id And.left
  have leftFits := valid.2.1.trans_lt (cap_fits hi)
  have widthCap : needed v p ≤ cap i := by
    have hw := plan.width
    unfold cap
    omega
  have widthFits := widthCap.trans_lt (cap_fits hi)
  have shiftEq : (v.exponent.val -
      (if a.words.val = [] then v.exponent else a.exponent).val).toNat = p.right_shift.val := by
    rw [← plan.base]
    have h := plan.shift
    omega
  obtain ⟨chosen, alignRun, _, _, compose⟩ :=
    SignedSumAccumulator.statement contracts.1 contracts.2 a v valid.1 plan.view.normal sorted leftFits
      (by rw [shiftEq]; exact widthFits)
  have same : chosen = p := Result.ok_injective (alignRun.symm.trans plan.align)
  subst chosen
  obtain ⟨rhs, out, prepared, normal, addRun, _, exactSum⟩ :=
    compose work (by rw [shiftEq]; exact scratch)
  have rhsSize := size contracts.1 v p work rhs scratch prepared
  have exponentAligned : a.words.val = [] ∨ a.exponent = p.exponent := by
    by_cases empty : a.words.val = []
    · exact Or.inl empty
    · exact Or.inr (by rw [plan.base, ite_eq_right empty])
  obtain ⟨sum, sumRun, canon, signedSum⟩ :=
    SignedSumAccumulator.aligned contracts.2 a p.exponent ⟨rhs, v.negative⟩ valid.1 normal
      leftFits (rhsSize.trans_lt widthFits) exponentAligned
  have sameSum : sum = out := Result.ok_injective (sumRun.symm.trans addRun)
  subst sum
  have outSize := growth a.words.val rhs.val out.words.val a.negative v.negative
    out.negative canon.1 signedSum
  refine ⟨rhs, out, ⟨prepared, normal, rhsSize, addRun, canon, ?_, ?_⟩⟩
  · rwa [plan.view.exact] at exactSum
  · refine ⟨canon.1, ?_, ?_⟩
    · calc
        out.words.val.length ≤ max a.words.val.length rhs.val.length + 1 := outSize
        _ ≤ cap i + 1 := Nat.add_le_add_right
          (max_le valid.2.1 (rhsSize.trans widthCap)) 1
        _ ≤ cap (i + 1) := by simp only [cap]; omega
    · intro empty
      simpa only [ite_eq_left empty] using canon.2

end Feelite.SumBandFold
