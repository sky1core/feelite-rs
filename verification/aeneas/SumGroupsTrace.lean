import SumGroupsSpec

namespace Feelite.SumGroups

open SumGroupsSpec
open SumBandFoldSpec (Trace Step Scratch Edge)

theorem trace : TraceStatement := by
  intro i a xs P Q input finishOut
  induction xs generalizing i a with
  | nil =>
    change P a at input
    change Q a ∧ ∃ out, Q out
    have result := finishOut a (show a = a from rfl) input
    exact ⟨result, a, result⟩
  | cons x xs ih =>
    change Step i a x (fun z => Trace (i + 1) z xs P) at input
    obtain ⟨v, p, plan, scratch, edges⟩ := input
    have next (work) (valid : Scratch v p work) :
        ∃ rhs z, Edge i a x v p work rhs z ∧
          (Trace (i + 1) z xs Q ∧ ∃ out, Q out) := by
      obtain ⟨rhs, z, edge, rest⟩ := edges work valid
      refine ⟨rhs, z, edge, ih (i + 1) z rest ?_⟩
      intro out reachable result
      apply finishOut out _ result
      rw [Reach]
      exact ⟨v, p, work, rhs, z, plan, valid, edge, reachable⟩
    constructor
    · change Step i a x (fun z => Trace (i + 1) z xs Q)
      refine ⟨v, p, plan, scratch, ?_⟩
      intro work valid
      obtain ⟨rhs, z, edge, rest⟩ := next work valid
      exact ⟨rhs, z, edge, rest.1⟩
    · obtain ⟨work, valid⟩ := scratch
      obtain ⟨_, _, _, rest⟩ := next work valid
      exact rest.2

end Feelite.SumGroups
