import SampleRatioScaling

namespace Feelite.DecimalRootGrid

open Aeneas Aeneas.Std Result
open SampleRatioScalingSpec
open feelite_decnum
open feelite_decnum.fixed_sqrt.sample_ratio

theorem sqrt_grid (s : Slice U64) (e : I128) (scale : DecimalScale)
    (legal : scale.val ≤ 38) (exponent : |e.val| ≤ 2 ^ 64) :
    ∃ out, ratio_scaling s e scale = ok out ∧ Chosen s (shift e scale) out :=
  SampleRatioScaling.statement s e scale legal exponent

end Feelite.DecimalRootGrid

#print axioms Feelite.DecimalRootGrid.sqrt_grid
