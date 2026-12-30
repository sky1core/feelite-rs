import SumAcrossBandsSpec

namespace Feelite.SumAcrossBands

open Aeneas Aeneas.Std
open SumAcrossBandsSpec

theorem capacity : CapacityStatement := by
  intro n os size covered
  rcases Usize.bounds_eq with platform | platform
  · refine ⟨U32.max, ?_, ?_⟩
    · rcases covered with wide | span
      · rw [platform, U32.max_eq, U64.max_eq] at wide
        omega
      · exact span
    · unfold Room width SumBandFoldSpec.cap SumDecimalAlignmentSpec.count
      rw [platform, U32.max_eq]
      omega
  · refine ⟨U64.max, ?_, ?_⟩
    · intro a _ b _
      have lower : -9223372036854775808 ≤ a.exponent.val := a.exponent.hBounds.1
      have upper : b.exponent.val < 9223372036854775808 := b.exponent.hBounds.2
      rw [U64.max_eq]
      omega
    · unfold Room width SumBandFoldSpec.cap SumDecimalAlignmentSpec.count
      rw [platform, U64.max_eq]
      omega

end Feelite.SumAcrossBands
