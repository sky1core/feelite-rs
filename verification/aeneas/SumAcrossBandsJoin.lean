import SumAcrossBandsSpec
import SumSpanRejectionProof

namespace Feelite.SumAcrossBands

open SumAcrossBandsSpec
open SumGroupsSpec (kept)
open SumBandFoldSpec (total)

theorem satisfiable : SumGroupsSpec.Satisfiable := SumSpanRejection.satisfiable

theorem composed (capacity : CapacityStatement) (inputs : InputsStatement)
    (plan : PlanStatement) (edge : EdgeStatement) (progress : ProgressStatement)
    (chain : ChainStatement) (run : RunStatement) (start : StartStatement) :
    Statement := by
  intro c xs length
  obtain ⟨ready, all⟩ := SumSpanRejection.statement c xs length
  refine ⟨ready, ?_⟩
  intro ys zs converted arranged
  obtain ⟨pair, forOutputs⟩ := all ys zs converted arranged
  refine ⟨pair, ?_⟩
  intro gs os partition produced
  obtain ⟨empty, _, _, wide⟩ := forOutputs gs os partition produced
  obtain ⟨size, _, _, _, _, forGroups⟩ :=
    (SumGroups.statement c xs length).2 ys converted |>.2 zs arranged
  obtain ⟨eq, _, _, apart⟩ := (forGroups gs partition).2.2 os produced
  have merge : ∀ d, Span d (kept os) → Room xs.length d →
      ResultFor xs.length d (kept os) (total xs) := by
    intro d span room
    have count : gs.flatten.length ≤ xs.length := by rw [partition.1]; exact size
    obtain ⟨len, valid⟩ := inputs xs.length d gs os ⟨rfl, partition.2⟩ count produced apart span
    rw [← eq]
    exact start chain plan edge progress run c.2 xs.length d _ room len valid
  refine ⟨empty, wide, merge, ?_⟩
  intro covered
  obtain ⟨d, span, room⟩ := capacity xs.length (kept os) length covered
  exact ⟨d, span, room, merge d span room⟩

end Feelite.SumAcrossBands
