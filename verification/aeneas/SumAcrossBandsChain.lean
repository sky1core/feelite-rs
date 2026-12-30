import SumAcrossBandsSpec
import SumBandFoldFinish

namespace Feelite.SumAcrossBands

open Aeneas Aeneas.Std
open SumAcrossBandsSpec
open SignedSumAccumulatorSpec (value)
open SumGroupsSpec (subtotalSum)
open private value_zero_iff from SumBandFoldFinish

theorem chain : ChainStatement := by
  intro planStep edgeStep progress contracts n d i a bs q room safe total
  induction bs generalizing i a with
  | nil =>
    change Final n d q a
    have index : i ≤ n := by simpa only [List.length_nil, Nat.add_zero] using safe.1
    obtain ⟨normal, length, zeroForm⟩ := safe.2.1
    have lengthBound : a.words.val.length ≤ width n d n :=
      length.trans (Nat.add_le_add_left index _)
    have bytes : 8 * a.words.val.length ≤ Usize.max / 2 := by
      have roomBound : 16 * width n d n ≤ Usize.max := room
      omega
    have exactValue : value a = q := by
      simpa only [subtotalSum, List.map_nil, List.sum_nil, add_zero] using total
    have emptyIff : q = 0 ↔ a.words.val = [] :=
      exactValue ▸ value_zero_iff normal
    refine ⟨⟨normal, lengthBound, zeroForm⟩, bytes, exactValue, emptyIff,
      fun h => zeroForm (emptyIff.mp h), ?_⟩
    rw [exactValue]
    exact DivisionProof.stored_iff_fits q
  | cons b bs ih =>
    have index : i < n := by
      have remaining := safe.1
      simp only [List.length_cons] at remaining
      omega
    have good := safe.2.2.1.1 b List.mem_cons_self
    have ahead := safe.2.2.2 b List.mem_cons_self
    obtain ⟨p, plan, scratch⟩ := planStep n d a b room ahead good
    refine ⟨p, plan, scratch, ?_⟩
    intro work valid
    obtain ⟨rhs, out, edge⟩ := edgeStep contracts n d i a b p work room index safe.2.1
      good ahead plan valid
    have next := progress n d i a b bs p work rhs out safe plan edge
    have nextTotal : value out + subtotalSum bs = q := by
      rw [edge.exact, add_assoc]
      simpa only [subtotalSum, List.map_cons, List.sum_cons] using total
    exact ⟨rhs, out, edge, ih (i + 1) out next nextTotal⟩

end Feelite.SumAcrossBands
