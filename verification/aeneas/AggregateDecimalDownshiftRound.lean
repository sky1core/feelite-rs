import AggregateDecimalDownshiftSpec

namespace Feelite.AggregateDecimalDownshift

open AggregateDecimalDownshiftSpec Aeneas Aeneas.Std

private theorem nearest_of_half_bound (x y den z : Int) (positive : 0 < den)
    (bound : 2 * |x - y * den| ≤ den)
    (even_at_midpoint : 2 * |x - y * den| = den → y % 2 = 0) :
    |x - y * den| ≤ |x - z * den| ∧
      (z ≠ y → |x - y * den| = |x - z * den| → y % 2 = 0) := by
  by_cases same : z = y
  · subst z
    simp
  have one_le_step : 1 ≤ |z - y| := by
    rcases lt_or_gt_of_ne same with lower | upper
    · rw [abs_of_neg (sub_neg.mpr lower)]
      omega
    · rw [abs_of_pos (sub_pos.mpr upper)]
      omega
  have separation : den ≤ |(z - y) * den| := by
    rw [abs_mul, abs_of_pos positive]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right one_le_step positive.le
  have triangle : |(z - y) * den| ≤ |x - y * den| + |x - z * den| := by
    rw [show (z - y) * den = (x - y * den) + -(x - z * den) by ring]
    simpa only [abs_neg] using abs_add_le (x - y * den) (-(x - z * den))
  constructor
  · omega
  · intro _ tied
    apply even_at_midpoint
    omega

private theorem rounded_half_bound (q rem den : Nat) (remainder_lt : rem < den) :
    let choice : Int := (rounded q (up q rem den) : Nat)
    let distance := |(q : Int) * den + rem - choice * den|
    2 * distance ≤ (den : Int) ∧ (2 * distance = (den : Int) → choice % 2 = 0) := by
  dsimp only
  by_cases increment : den < 2 * rem ∨ (den = 2 * rem ∧ q % 2 = 1)
  · have choice : (rounded q (up q rem den) : Int) = (q : Int) + 1 := by
      simp [rounded, up, increment]
    have negative : (rem : Int) - den < 0 := by omega
    rw [choice, show (q : Int) * den + rem - ((q : Int) + 1) * den = (rem : Int) - den by ring,
      abs_of_neg negative]
    constructor
    · omega
    · intro midpoint
      omega
  · have choice : (rounded q (up q rem den) : Int) = (q : Int) := by
      simp [rounded, up, increment]
    rw [choice, show (q : Int) * den + rem - (q : Int) * den = (rem : Int) by ring,
      abs_of_nonneg (Int.natCast_nonneg rem)]
    constructor
    · omega
    · intro midpoint
      omega

theorem nearest : RoundStatement := by
  intro q rem den remainder_lt
  let choice := rounded q (up q rem den)
  obtain ⟨bound, even_at_midpoint⟩ := rounded_half_bound q rem den remainder_lt
  change Nearest (q * den + rem) den choice
  intro negative z
  dsimp only
  have positive : 0 < (den : Int) := by omega
  have signed_distance :
      |signed (q * den + rem) negative - signed choice negative * (den : Int)| =
        |(q : Int) * den + rem - (choice : Int) * den| := by
    cases negative
    · simp [signed, Nat.cast_add, Nat.cast_mul]
    · simpa only [signed, ite_true, Nat.cast_add, Nat.cast_mul, neg_mul, neg_sub_neg] using
        (abs_sub_comm ((choice : Int) * den) ((q : Int) * den + rem))
  apply nearest_of_half_bound _ _ _ z positive
  · rw [signed_distance]
    exact bound
  · rw [signed_distance]
    intro midpoint
    have even := even_at_midpoint midpoint
    cases negative
    · exact even
    · change (-(choice : Int)) % 2 = 0
      omega

end Feelite.AggregateDecimalDownshift
