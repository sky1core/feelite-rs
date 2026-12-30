import SumSpanRejectionSpec

namespace Feelite.SumSpanRejection

open SumSpanRejectionSpec
open SumGroupsSpec (Separated subtotalSum)
open DivisionSpec (decimalValue FitsStorage)

theorem wide_call : WideStatement := by
  intro impossible gapStatement decision lowerStatement os separated nonzero tailScaled a b rest shape
  subst os
  unfold Separated at separated
  have apart := (List.pairwise_cons.mp separated).1 b List.mem_cons_self
  obtain ⟨k, gap⟩ := gapStatement a.exponent b.exponent (by omega)
  obtain ⟨words, nonzeroValue⟩ := nonzero a List.mem_cons_self
  obtain ⟨m, p, lower⟩ := lowerStatement a words nonzeroValue
  obtain ⟨hit, call, decisionAtGap⟩ := decision.2 k m p lower.room
  refine ⟨k, m, p, hit, rfl, rfl, gap, lower, call, ?_, ?_⟩
  · rw [decisionAtGap]
    have digits := lower.digits
    have padding := lower.padding
    omega
  · intro rejected
    obtain ⟨magnitudeGap, paddingGap⟩ := decisionAtGap.mp rejected
    obtain ⟨h, hNonzero, tailSum⟩ := tailScaled a (b :: rest) rfl b rest rfl
    change ¬ FitsStorage
      (decimalValue (Coefficient a) a.exponent.val + subtotalSum (b :: rest))
    rw [tailSum, ← gap.exact]
    exact impossible _ _ _ _ _ _ lower.low hNonzero magnitudeGap paddingGap

end Feelite.SumSpanRejection
