import SquareRootMidpointSpec
import RestoringSquareRootPremises

namespace Feelite.SquareRootMidpoint

open Aeneas Aeneas.Std
open SquareRootMidpointSpec

theorem satisfiable : Satisfiable := RestoringSquareRoot.satisfiable

theorem composed (restore : RestoreStatement) (ready : ReadyStatement)
    (direct : DirectStatement) (choice : ChoiceStatement) :
    Statement := by
  intro c input root rem trial initial width d r b k a sticky parts
  obtain ⟨out, used, ext, run, correct, count, zero, padded, cmp⟩ :=
    restore c input root rem trial initial width
  have h := ready d r b k a sticky parts _ _ _ used correct.exact correct.bound zero
  refine ⟨out, used, run, correct, count, h, ?_⟩
  unfold Direct
  split
  · next exactFlag => exact choice.1 _ _ _ h.1 (h.2.mp exactFlag)
  · obtain ⟨left, right, side⟩ := direct d r b k a sticky parts _ _ _ correct.exact
    obtain ⟨inc, decision, nearest⟩ := choice.2 _ _ _ _ h.1 side
    exact ⟨ext, _, inc, padded, cmp, left, right, side, decision, nearest⟩

end Feelite.SquareRootMidpoint
