import SquareRootStorageDecisionSpec
import RestoringSquareRootPremises
import SquareRootResultStoragePremises

namespace Feelite.SquareRootStorageDecision

open SquareRootStorageDecisionSpec

theorem satisfiable : Satisfiable := by
  obtain ⟨r, hr⟩ := RestoringSquareRoot.satisfiable
  obtain ⟨s, hs⟩ := SquareRootResultStorage.satisfiable
  exact ⟨r, { s with rPosition := r.rPosition, mapOr := r.mapOr }, hr,
    ⟨hr.rPosition, hr.mapOr, hs.normalize⟩, rfl, rfl⟩

end Feelite.SquareRootStorageDecision
