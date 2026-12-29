import AggregateDecimalExpansionSpec
import AggregateDigitStreamOverflow

namespace Feelite.AggregateDecimalExpansion

open AggregateDecimalExpansionSpec AggregateDecimalDownshiftSpec

private theorem within_half {a d q : Nat} (hd : 0 < d) (best : Nearest a d q) :
    2 * (q * d) ≤ 2 * a + d ∧ 2 * a ≤ 2 * (q * d) + d := by
  have left := (best false ((q : Int) - 1)).1
  have right := (best false ((q : Int) + 1)).1
  simp only [signed, Bool.false_eq_true, ↓reduceIte, sub_mul, add_mul, one_mul,
    ← Int.natCast_mul] at left right
  rw [abs_eq_max_neg, abs_eq_max_neg] at left right
  omega

theorem reject : RejectionStatement := by
  intro n d k hd bound large nonterm q best c z eq
  obtain ⟨upper, lower⟩ := within_half hd best
  exact AggregateDigitStream.overflow_correct n d k q hd bound large
    (fun h => nonterm ⟨k, h⟩) upper lower c z eq

end Feelite.AggregateDecimalExpansion
