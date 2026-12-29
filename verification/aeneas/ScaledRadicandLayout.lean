import ScaledRadicandSpec

namespace Feelite.ScaledRadicand

open ScaledRadicandSpec
open Aeneas Aeneas.Std
open RestoringSquareRootSpec (Words Inputs)

private theorem split_zeros (scratch : Words) {size atIndex : Nat}
    (zeros : scratch.val = List.replicate size 0#u64) (within : atIndex ≤ size) :
    ∃ (left right : Words), left.val = List.replicate atIndex 0#u64 ∧
      right.val = List.replicate (size - atIndex) 0#u64 := by
  have sizeBound : size ≤ Usize.max := by
    simpa only [zeros, List.length_replicate] using scratch.property
  let index := Usize.ofNatCore atIndex (by
    change atIndex < 2 ^ System.Platform.numBits
    rw [← Usize.max_succ_eq_pow]
    omega)
  have indexVal : index.val = atIndex := Usize.ofNatCore_val_eq _
  have indexBound : index ≤ scratch.length := by
    change index.val ≤ scratch.val.length
    simpa only [indexVal, zeros, List.length_replicate] using within
  obtain ⟨⟨⟨left, right⟩, _⟩, _, _, _, take, drop, _⟩ :=
    DivisionProof.checked (core.slice.Slice.split_at_mut.spec scratch index indexBound)
  dsimp only at take drop
  refine ⟨left, right, ?_, ?_⟩
  · rw [take, zeros, indexVal, List.take_replicate, Nat.min_eq_left within]
  · rw [drop, zeros, indexVal, List.drop_replicate]

theorem layout : LayoutStatement := by
  intro input indexBound
  dsimp only
  let len := rootLen input.val.length
  have totalBound : len * 3 + 2 ≤ Usize.max := by
    have smallBound : 5 ≤ Usize.max :=
      (show 5 ≤ 4294967295 by decide).trans Usize.cMax_bound_concrete.1
    dsimp only [len, rootLen]
    omega
  have room : input.val.length + 2 ≤ 2 * len := by
    dsimp only [len, rootLen]
    omega
  refine ⟨totalBound, ?_, ?_⟩
  · let scratch : Words := Slice.from (List.replicate (len * 3 + 2) 0#u64)
      (by simpa only [List.length_replicate] using totalBound)
    have scratchZeros : scratch.val = List.replicate (len * 3 + 2) 0#u64 :=
      Slice.from_val _ _
    obtain ⟨root, remaining, rootZeros, remainingZeros⟩ :=
      split_zeros scratch scratchZeros (show len ≤ len * 3 + 2 by omega)
    obtain ⟨rem, trial, remZeros, trialZeros⟩ :=
      split_zeros remaining remainingZeros (show len + 1 ≤ len * 3 + 2 - len by omega)
    have trialLen : len * 3 + 2 - len - (len + 1) = len + 1 := by omega
    exact ⟨root, rem, trial, rootZeros, remZeros, trialLen ▸ trialZeros⟩
  · intro root rem trial buffers
    obtain ⟨rootZeros, remZeros, trialZeros⟩ := buffers
    have rootLenEq : root.val.length = len := by rw [rootZeros, List.length_replicate]
    have remLenEq : rem.val.length = len + 1 := by rw [remZeros, List.length_replicate]
    have trialLenEq : trial.val.length = len + 1 := by rw [trialZeros, List.length_replicate]
    refine ⟨⟨indexBound, ?_, ?_, remLenEq.trans trialLenEq.symm, ?_, ?_⟩, ?_, ?_⟩
    · rw [rootLenEq]
      omega
    · rw [rootLenEq, remLenEq]
      omega
    · rw [rootZeros, DivisionProof.words_replicate_zero]
    · rw [remZeros, DivisionProof.words_replicate_zero]
    · rw [rootLenEq, remLenEq]
    · simpa only [rootLenEq] using room

end Feelite.ScaledRadicand
