import ScaledRadicandSpec

namespace Feelite.ScaledRadicand

open ScaledRadicandSpec

theorem domain : DomainStatement := by
  intro e
  have lower : -(2 ^ 63 : Int) ≤ e.val := by scalar_tac
  unfold SquareRootResultStorageSpec.Domain
  omega

end Feelite.ScaledRadicand
