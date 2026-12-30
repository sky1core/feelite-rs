import RestoringSquareRootSpec
import DivisionCarry
import Batteries.Tactic.OpenPrivate

namespace Feelite.RestoringSquareRoot

open Aeneas Aeneas.Std Result ControlFlow
open RestoringSquareRootSpec
open DivisionCorePremises (wordsValue radix)
open DivisionProof (checked)
open feelite_decnum
open private walk_correct doubleWord doubleWord_correct from DivisionCarry

private def shiftPairWord (word carry : U64) : Result (U64 × U64) := do
  let high ← word >>> 62#i32
  let low ← word <<< 2#i32
  .ok (low ||| carry, high)

private theorem shiftPairWord_correct (word carry : U64) (hc : carry.val < 4) :
    shiftPairWord word carry ⦃ low high => high.val < 4 ∧
      low.val + high.val * radix = word.val * 4 + carry.val ⦄ := by
  unfold shiftPairWord
  apply WP.spec_bind (U64.ShiftRight_IScalar_spec word 62#i32 (by decide) (by decide))
  intro high hhigh
  apply WP.spec_bind (U64.ShiftLeft_IScalar_spec word 2#i32 (by decide) (by decide))
  intro low hlow
  simp only [WP.spec_ok]
  have hword := U64.lt_succ_max word
  have hhighVal : high.val = word.val / 2 ^ 62 :=
    hhigh.1.trans (Nat.shiftRight_eq_div_pow ..)
  have hlowVal : low.val = word.val * 4 % radix := hlow.1.trans (by
    rw [Nat.shiftLeft_eq]
    change word.val * 4 % U64.size = word.val * 4 % radix
    rw [show U64.size = radix by simp [U64.size, U64.numBits, radix]])
  have hor : (low ||| carry).val = low.val + carry.val := by
    change low.val ||| carry.val = _
    have hshift : low.val = (low.val / 4) <<< 2 := by
      rw [Nat.shiftLeft_eq, hlowVal]
      unfold radix
      omega
    conv_lhs => rw [hshift]
    rw [← Nat.shiftLeft_add_eq_or_of_lt (i := 2) hc, ← hshift]
  change high.val < 4 ∧ (low ||| carry).val + high.val * radix = word.val * 4 + carry.val
  rw [hor, hhighVal, hlowVal]
  unfold radix
  change word.val < 2 ^ 64 at hword
  omega

private theorem value_without_carry {low carry capacity value : Nat}
    (hvalue : low + carry * capacity = value) (fits : value < capacity) : low = value := by
  have hzero : carry = 0 := by
    by_contra hne
    have hle := Nat.mul_le_mul_right capacity (show 1 ≤ carry by omega)
    simp only [Nat.one_mul] at hle
    omega
  simpa only [hzero, Nat.zero_mul, Nat.add_zero] using hvalue

private theorem shift_pair_body :
    (fun ((it, back, carry) : Iter × (Iter → Iter) × U64) => do
      let (o, next, update) ← core.slice.iter.IteratorIterMut.next it
      match o with
      | none => .ok (.done (back (update next none)))
      | some word =>
        let (low, high) ← shiftPairWord word carry
        .ok (.cont (next, fun tail => back (update tail (some low)), high))) =
    (fun (it, back, carry) => fixed_sqrt.shift_pair_loop.body it back carry) := by
  funext state
  obtain ⟨it, back, carry⟩ := state
  unfold fixed_sqrt.shift_pair_loop.body
  dsimp only
  congr 1
  funext x
  obtain ⟨o, next, update⟩ := x
  cases o <;> simp [shiftPairWord, Std.lift]

private theorem shift_bit_body :
    (fun ((it, back, carry) : Iter × (Iter → Iter) × U64) => do
      let (o, next, update) ← core.slice.iter.IteratorIterMut.next it
      match o with
      | none => .ok (.done (next, fun tail => back (update tail none)))
      | some word =>
        let (low, high) ← doubleWord word carry
        .ok (.cont (next, fun tail => back (update tail (some low)), high))) =
    (fun (it, back, carry) => fixed_sqrt.restoring_root_into_loop0_loop0.body it back carry) := by
  funext state
  obtain ⟨it, back, carry⟩ := state
  unfold fixed_sqrt.restoring_root_into_loop0_loop0.body
  dsimp only
  congr 1
  funext x
  obtain ⟨o, next, update⟩ := x
  cases o <;> simp [doubleWord, Std.lift]

theorem shift_pair_correct (c : ContractsFor extracted) (xs : Words) (p : U64) (hp : p.val < 4)
    (fits : wordsValue xs.val * 4 + p.val < radix ^ xs.val.length) :
    ∃ out, fixed_sqrt.shift_pair xs p = .ok out ∧ out.val.length = xs.val.length ∧
      wordsValue out.val = wordsValue xs.val * 4 + p.val := by
  have walk := walk_correct xs p 4 (fun carry => carry.val < 4) hp
    shiftPairWord shiftPairWord_correct
    (fun _ it back => back it)
    (fun out => out.slice.val.length = xs.val.length ∧
      wordsValue out.slice.val = wordsValue xs.val * 4 + p.val)
    (fun _ _ _ _ hlen hval => ⟨hlen, value_without_carry hval fits⟩)
  have run : fixed_sqrt.shift_pair_loop ⟨xs, 0⟩ id p ⦃ out =>
      out.slice.val.length = xs.val.length ∧
      wordsValue out.slice.val = wordsValue xs.val * 4 + p.val ⦄ := by
    unfold fixed_sqrt.shift_pair_loop
    rw [← shift_pair_body]
    exact walk
  obtain ⟨it, hrun, hlen, hval⟩ := checked run
  have hiter := c.intoIter xs
  change MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter xs =
    core.slice.Slice.iter_mut xs at hiter
  refine ⟨it.slice, ?_, hlen, hval⟩
  rw [fixed_sqrt.shift_pair, hiter]
  simp only [core.slice.Slice.iter_mut, Std.bind_ok]
  change Std.bind (fixed_sqrt.shift_pair_loop ⟨xs, 0⟩ id p)
    (fun out => .ok out.slice) = .ok it.slice
  rw [hrun, Std.bind_ok]

theorem shift_bit_correct (xs : Words) (p : U64) (hp : p.val ≤ 1)
    (fits : wordsValue xs.val * 2 + p.val < radix ^ xs.val.length) :
    ∃ it back, fixed_sqrt.restoring_root_into_loop0_loop0 ⟨xs, 0⟩ id p = .ok (it, back) ∧
      (back it).slice.val.length = xs.val.length ∧
      wordsValue (back it).slice.val = wordsValue xs.val * 2 + p.val := by
  have walk := walk_correct xs p 2 (fun carry => carry.val ≤ 1) hp doubleWord doubleWord_correct
    (fun _ it back => (it, back))
    (fun (it, back) => (back it).slice.val.length = xs.val.length ∧
      wordsValue (back it).slice.val = wordsValue xs.val * 2 + p.val)
    (fun _ _ _ _ hlen hval => ⟨hlen, value_without_carry hval fits⟩)
  have run : fixed_sqrt.restoring_root_into_loop0_loop0 ⟨xs, 0⟩ id p ⦃ (it, back) =>
      (back it).slice.val.length = xs.val.length ∧
      wordsValue (back it).slice.val = wordsValue xs.val * 2 + p.val ⦄ := by
    unfold fixed_sqrt.restoring_root_into_loop0_loop0
    rw [← shift_bit_body]
    exact walk
  obtain ⟨⟨it, back⟩, hrun, hlen, hval⟩ := checked run
  exact ⟨it, back, hrun, hlen, hval⟩

end Feelite.RestoringSquareRoot
