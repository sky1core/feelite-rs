import SumSpanRejectionSpec
import SumGroupsProof

namespace Feelite.SumSpanRejection

open SumSpanRejectionSpec
open SumGroupsSpec (subtotalSum)

theorem satisfiable : SumGroupsSpec.Satisfiable := SumGroups.satisfiable

private theorem scaled_zero_iff {os} (scaled : Scaled os) :
    subtotalSum os = 0 ↔ os = [] := by
  cases os with
  | nil => simp [subtotalSum]
  | cons a tail =>
    obtain ⟨h, nonzero, eq⟩ := scaled a tail rfl
    rw [eq, DivisionProof.decimalValue_eq]
    have power : (10 : ℚ) ^ a.exponent.val ≠ 0 := zpow_ne_zero _ (by decide)
    simp [nonzero, power]

theorem composed (imp : Impossible) (gap : GapStatement) (lower : LowerStatement)
    (decision : DecisionStatement) (pair : PairStatement) (small : SmallStatement)
    (lead : LeadStatement) (dominance : DominanceStatement) (wide : WideStatement) :
    Statement := by
  intro c xs bound
  obtain ⟨existsYs, forYs⟩ := SumGroups.statement c xs bound
  constructor
  · obtain ⟨ys, converted⟩ := existsYs
    obtain ⟨zs, arranged⟩ := (forYs ys converted).1
    obtain ⟨_, _, _, _, ⟨gs, partition⟩, forGs⟩ := (forYs ys converted).2 zs arranged
    obtain ⟨os, produced⟩ := (forGs gs partition).2.1
    exact ⟨ys, zs, gs, os, converted, arranged, partition, produced⟩
  intro ys zs converted arranged
  obtain ⟨len, eq, _, inputs, _, forGs⟩ := (forYs ys converted).2 zs arranged
  constructor
  · rw [← eq]
    exact pair imp gap decision zs arranged.2 inputs
  intro gs os partition produced
  obtain ⟨sum, _, live, apart⟩ := (forGs gs partition).2.2 os produced
  have size := len.trans bound
  rw [← partition.1] at size
  obtain ⟨scaled, tail⟩ := dominance small lead gs os produced partition.2.2 size
  rw [← sum]
  exact ⟨scaled_zero_iff scaled, scaled, tail, wide imp gap decision lower _ apart live tail⟩

end Feelite.SumSpanRejection
