import SumAcrossBandsSpec
import SignedSumAccumulatorProof
import SumBandFoldSize
import SumBandFoldGrowth

namespace Feelite.SumAcrossBands

open Aeneas Aeneas.Std
open SumAcrossBandsSpec
open SumBandFoldSpec (cap needed)

theorem edge : EdgeStatement := by
  intro contracts n d i a b p work room hi state good ahead plan scratch
  change 16 * width n d n ≤ Usize.max at room
  have positive : 0 < width n d n := by
    simp only [width, cap]
    omega
  have roomFits : width n d n < Usize.max := by omega
  have stepBound : width n d (i + 1) ≤ width n d n := by
    simp only [width]
    omega
  have leftFits : a.words.val.length < Usize.max :=
    state.2.1.trans_lt ((Nat.le_succ _ : width n d i ≤ width n d (i + 1)).trans
      stepBound |>.trans_lt roomFits)
  have neededFits : needed (view b) p < Usize.max :=
    plan.bound.trans_lt (Nat.le_add_right _ n |>.trans_lt roomFits)
  have sorted : a.words.val = [] ∨ a.exponent.val ≤ b.exponent.val :=
    ahead.imp id And.left
  have shiftEq : ((view b).exponent.val -
      (if a.words.val = [] then (view b).exponent else a.exponent).val).toNat =
        p.right_shift.val := by
    rw [show (view b).exponent = b.exponent from rfl, ← plan.base]
    have shift := plan.shift
    omega
  obtain ⟨chosen, alignRun, _, _, compose⟩ :=
    SignedSumAccumulator.statement contracts.1 contracts.2 a (view b) state.1 good.1 sorted leftFits
      (by rw [shiftEq]; exact neededFits)
  have samePlan : chosen = p := Result.ok_injective (alignRun.symm.trans plan.align)
  subst chosen
  obtain ⟨rhs, out, prepared, normal, addRun, _, exactSum⟩ :=
    compose work (by rw [shiftEq]; exact scratch)
  have rhsSize := SumBandFold.size contracts.1 (view b) p work rhs scratch prepared
  have exponentAligned : a.words.val = [] ∨ a.exponent = p.exponent := by
    by_cases empty : a.words.val = []
    · exact Or.inl empty
    · exact Or.inr (by rw [plan.base, ite_eq_right empty])
  obtain ⟨sum, sumRun, canon, signedSum⟩ :=
    SignedSumAccumulator.aligned contracts.2 a p.exponent ⟨rhs, b.negative⟩ state.1 normal
      leftFits (rhsSize.trans_lt neededFits) exponentAligned
  have sameSum : sum = out := Result.ok_injective (sumRun.symm.trans addRun)
  subst sum
  have outSize := SumBandFold.growth a.words.val rhs.val out.words.val a.negative b.negative
    out.negative canon.1 signedSum
  have rhsBound : rhs.val.length ≤ width n d i :=
    rhsSize.trans (plan.bound.trans (Nat.le_add_right _ i))
  have outBound : out.words.val.length ≤ width n d (i + 1) :=
    outSize.trans (Nat.add_le_add_right (max_le state.2.1 rhsBound) 1)
  have outBytes : 8 * out.words.val.length ≤ Usize.max / 2 := by
    have outRoom := outBound.trans stepBound
    omega
  refine ⟨rhs, out, ⟨prepared, normal, rhsSize, addRun, canon, exactSum, ?_, outBytes⟩⟩
  refine ⟨canon.1, outBound, ?_⟩
  intro empty
  simpa only [ite_eq_left empty] using canon.2

end Feelite.SumAcrossBands
