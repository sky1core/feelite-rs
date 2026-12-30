import AggregateDecimalExpansionSpec
import AggregateDecimalDownshiftRound

namespace Feelite.AggregateDecimalExpansion

open AggregateDecimalExpansionSpec
open Aeneas Aeneas.Std
open feelite_decnum

theorem choice : ChoiceStatement := by
  intro q t d ht
  obtain ⟨c, subOk, complementValue, _⟩ := DivisionProof.checked (U64.sub_spec ht.le)
  have aboveHalf : t > c ↔ d.val < 2 * t.val := by
    rw [show t > c ↔ c.val < t.val from UScalar.lt_equiv c t, complementValue]
    omega
  have atHalf : t = c ↔ d.val = 2 * t.val := by
    rw [show t = c ↔ t.val = c.val from UScalar.eq_equiv t c, complementValue]
    omega
  refine ⟨c, AggregateDecimalDownshiftSpec.up q t.val d.val, ⟨subOk, complementValue, ?_⟩,
    AggregateDecimalDownshift.nearest q t.val d.val ht⟩
  by_cases above : d.val < 2 * t.val
  · simp [round.half_even_increment, AggregateDecimalDownshiftSpec.up, above, aboveHalf.mpr above]
  · have notAbove : ¬t > c := mt aboveHalf.mp above
    by_cases midpoint : d.val = 2 * t.val
    · simp [round.half_even_increment, AggregateDecimalDownshiftSpec.up, midpoint, atHalf.mpr midpoint]
    · simp [round.half_even_increment, AggregateDecimalDownshiftSpec.up, above, notAbove, midpoint,
        mt atHalf.mp midpoint]

end Feelite.AggregateDecimalExpansion
