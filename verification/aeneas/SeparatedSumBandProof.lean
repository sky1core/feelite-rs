import SeparatedSumBandDecision
import SeparatedSumBandDominance
import SeparatedSumBandStorage

namespace Feelite.SeparatedSumBand

open SeparatedSumBandSpec

theorem pair_correct : PairStatement := by
  intro gap _
  refine ⟨_, decide_pair gap, decide_eq_true_iff, ?_⟩
  intro hit low high e bound ten nonzero
  exact pair_too_wide low high e gap.val bound ten nonzero (of_decide_eq_true hit)

theorem bands_correct : BandStatement := by
  intro gap bound padding w _ pos width hb hp
  refine ⟨_, decide_bands gap bound padding w width hb hp, decide_eq_true_iff, ?_⟩
  intro hit low e terms k last live small earlier nonzero
  exact bands_too_wide low _ e w gap.val pos live small
    (dominant terms k last earlier nonzero) (of_decide_eq_true hit)

#print axioms pair_correct
#print axioms dominant
#print axioms bands_correct

end Feelite.SeparatedSumBand
