import SumAcrossBandsSpec

namespace Feelite.SumAcrossBands

open Aeneas Aeneas.Std
open SumAcrossBandsSpec
open SignedSumAccumulatorSpec (Prepared)
open SumDecimalAlignmentSpec (Words)

private theorem prepared_unique {input work rhs₁ rhs₂ : Words} {d : U64}
    (first : Prepared input d work rhs₁) (second : Prepared input d work rhs₂) :
    rhs₁ = rhs₂ := by
  by_cases zero : d = 0#u64
  · simp only [Prepared, ite_eq_left zero] at first second
    subst rhs₁
    subst rhs₂
    rfl
  · simp only [Prepared, ite_eq_right zero] at first second
    obtain ⟨u₁, back₁, scale₁, _, prefix₁⟩ := first
    obtain ⟨u₂, back₂, scale₂, _, prefix₂⟩ := second
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (scale₁.symm.trans scale₂))
    exact Slice.ext rhs₁ rhs₂ (prefix₁.trans prefix₂.symm)

theorem run : RunStatement := by
  intro n d i a bs Q
  induction bs generalizing i a with
  | nil =>
    intro trace
    change Q a at trace
    refine ⟨⟨a, rfl⟩, ?_⟩
    intro last execution
    change last = a at execution
    subst last
    exact trace
  | cons b bs ih =>
    intro trace
    unfold Trace at trace
    obtain ⟨p, plan, someScratch, edges⟩ := trace
    constructor
    · obtain ⟨work, scratch⟩ := someScratch
      obtain ⟨rhs, out, edge, tail⟩ := edges work scratch
      obtain ⟨last, execution⟩ := (ih _ _ tail).1
      exact ⟨last, p, work, rhs, out, plan.align, scratch, edge.prepared, edge.add, execution⟩
    · intro last execution
      unfold Run at execution
      obtain ⟨p', work', rhs', out', align', scratch', prepared', add', tail'⟩ := execution
      have samePlan : p' = p := Result.ok_injective (align'.symm.trans plan.align)
      subst p'
      obtain ⟨rhs, out, edge, tail⟩ := edges work' scratch'
      have sameRhs : rhs' = rhs := prepared_unique prepared' edge.prepared
      subst rhs'
      have sameOut : out' = out := Result.ok_injective (add'.symm.trans edge.add)
      subst out'
      exact (ih _ _ tail).2 last tail'

end Feelite.SumAcrossBands
