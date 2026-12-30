import SumBandFoldSpec
import SignedSumAccumulatorProof

namespace Feelite.SumBandFold

open SumBandFoldSpec

theorem satisfiable : Satisfiable := by
  obtain ⟨d, _, _, initial, move, add, hd, _, ha⟩ := SignedSumAccumulator.satisfiable
  exact ⟨d, initial, move, add, hd, ha⟩

theorem composed (hb : BorrowStatement) (hp : PlanStatement) (hs : SizeStatement)
    (hg : GrowthStatement) (hm : MergeStatement) (hn : ProgressStatement)
    (hf : FoldStatement) (he : FinishStatement) : Statement := by
  intro c xs hlen hband
  have step : Next := by
    intro i a x hi ha hx
    obtain ⟨v, hv⟩ := hb c.1 x
    obtain ⟨p, hplan, hwork⟩ := hp i a x v hi hx hv
    refine ⟨v, p, hplan, hwork, ?_⟩
    intro work hw
    obtain ⟨rhs, out, hedge⟩ := hm hs hg c i a x v p work hi ha hx hplan hw
    exact ⟨rhs, out, hedge, trivial⟩
  have hstart : Valid 0 zero := by
    simp [Valid, SignedSumAccumulatorSpec.Normal, zero, SignedSumAccumulatorSpec.empty]
  have hfirst : ∀ x ys, xs = x :: ys → Ahead 0 zero x := by
    intro x ys _
    exact Or.inl rfl
  apply he xs
  simpa only [Nat.zero_add] using
    hf step hn 0 zero xs (by simpa only [Nat.zero_add] using hlen) hstart hband hfirst

end Feelite.SumBandFold
