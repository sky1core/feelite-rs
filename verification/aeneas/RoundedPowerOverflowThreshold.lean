import RoundedPowerDriverValueControls
import RoundedPowerOperationCoherence

namespace Feelite.RoundedPowerDriver

open Aeneas Aeneas.Std Result
open BoundarySpec
open BoundaryPowerSpec hiding Span Number Failure Outcome DivisionKind
open RestatementView (StoredValue stored ValidSlots)
open feelite.number (WideSlots)

private theorem nearest_distance {x : ℚ} {n : ℤ} (h : HalfEvenNearest x n) :
    |x - n| ≤ 1/2 := by
  rcases h with strict | ⟨tie, _⟩
  · exact strict.le
  · exact tie.le

private theorem nearest_crosses_even {x : ℚ} {n m : ℤ} (h : HalfEvenNearest x n) (evenM : Even m) :
    m ≤ n ↔ (m : ℚ) - 1/2 ≤ x := by
  obtain ⟨lo, hi⟩ := abs_le.mp (nearest_distance h)
  constructor
  · intro ge
    have geQ : (m : ℚ) ≤ (n : ℚ) := by exact_mod_cast ge
    linarith
  · intro ge
    by_contra bad
    have le : n ≤ m - 1 := by omega
    have leQ : (n : ℚ) ≤ (m : ℚ) - 1 := by exact_mod_cast le
    have en : (n : ℚ) = (m : ℚ) - 1 := by linarith
    have ex : x = (m : ℚ) - 1/2 := by linarith
    have tie : |x - (n : ℚ)| = 1/2 := by rw [ex, en]; ring_nf; norm_num
    have evenN : Even n := by
      rcases h with strict | ⟨_, even⟩
      · rw [tie] at strict
        exact False.elim ((lt_irrefl _) strict)
      · exact even
    have enZ : n = m - 1 := by exact_mod_cast en
    obtain ⟨a, ha⟩ := evenM
    obtain ⟨b, hb⟩ := evenN
    omega

private theorem threshold_count (s : ℕ) :
    (((10 : ℤ) ^ (38+s) : ℤ) : ℚ) = (10 : ℚ)^38 * (10 : ℚ)^s := by
  push_cast
  rw [pow_add]

private theorem threshold_count_even (s : ℕ) : Even ((10 : ℤ) ^ (38+s)) :=
  (by decide : Even (10 : ℤ)).pow_of_ne_zero (by omega)

private theorem overflow_threshold_nonneg (s : ℕ) {q : ℚ} (nonnegative : 0 ≤ q) :
    Overflows s q ↔ 2 * (10 : ℚ)^38 * (10 : ℚ)^s - 1 ≤ 2 * q * (10 : ℚ)^s := by
  let Q : ℚ := 10^s
  let L : ℚ := 10^38
  let m : ℤ := 10^(38+s)
  have count : (m : ℚ) = L * Q := threshold_count s
  have qpos : 0 < Q := by dsimp [Q]; positivity
  obtain ⟨r, rounds, _⟩ := rounded_existsUnique s q
  have original := rounds
  obtain ⟨n, near, eq⟩ := rounds
  have nonnegativeN : 0 ≤ n := by
    by_contra bad
    have nZ : n ≤ -1 := by omega
    have nQ : (n : ℚ) ≤ -1 := by exact_mod_cast nZ
    have qQ : 0 ≤ q*Q := mul_nonneg nonnegative qpos.le
    have h := (abs_le.mp (nearest_distance near)).2
    change q*Q - (n : ℚ) ≤ 1/2 at h
    linarith
  have nonnegativeR : 0 ≤ r := by
    rw [eq]
    exact div_nonneg (by exact_mod_cast nonnegativeN) qpos.le
  have roundedThreshold : L ≤ (n : ℚ)/Q ↔ m ≤ n := by
    rw [le_div_iff₀ qpos, ← count]
    constructor <;> intro h <;> exact_mod_cast h
  have crossed := nearest_crosses_even near (threshold_count_even s)
  change m ≤ n ↔ (m : ℚ) - 1/2 ≤ q * Q at crossed
  change Overflows s q ↔ 2 * L * Q - 1 ≤ 2 * q * Q
  rw [operation_overflow_iff_of_rounded original, abs_of_nonneg nonnegative,
    abs_of_nonneg nonnegativeR, eq, roundedThreshold, crossed, count]
  constructor
  · rintro (raw | rounded)
    · have product := mul_le_mul_of_nonneg_right raw qpos.le
      change L * Q ≤ q * Q at product
      linarith
    · change L * Q - 1/2 ≤ q * Q at rounded
      linarith
  · intro ge
    right
    linarith

theorem operation_overflow_threshold (s : ℕ) (q : ℚ) :
    Overflows s q ↔ 2 * (10 : ℚ)^38 * (10 : ℚ)^s - 1 ≤ 2 * |q| * (10 : ℚ)^s := by
  by_cases nonnegative : 0 ≤ q
  · rw [abs_of_nonneg nonnegative]
    exact overflow_threshold_nonneg s nonnegative
  · have neg : q < 0 := lt_of_not_ge nonnegative
    rw [abs_of_neg neg, ← overflow_threshold_nonneg s (neg_pos.mpr neg).le]
    exact ⟨overflows_neg, fun h => by simpa using overflows_neg h⟩

private theorem tie_value_of_nonneg (s : ℕ) {q r : ℚ}
    (eq : 2 * (10 : ℚ)^38 * (10 : ℚ)^s - 1 = 2 * q * (10 : ℚ)^s)
    (rounds : Rounded s q r) : r = (10 : ℚ)^38 := by
  let m : ℤ := 10^(38+s)
  have count : (m : ℚ) = (10 : ℚ)^38 * (10 : ℚ)^s := threshold_count s
  have tie : q * (10 : ℚ)^s - (m : ℚ) = -(1/2) := by
    rw [count]
    linarith
  have witness : Rounded s q ((10 : ℚ)^38) := by
    refine ⟨m, Or.inr ⟨?_, threshold_count_even s⟩, ?_⟩
    · rw [tie, abs_neg, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1/2)]
    · rw [count, mul_div_cancel_right₀ _ (by positivity)]
  exact rounded_unique rounds witness

theorem operation_overflow_threshold_tie (s : ℕ) {q r : ℚ}
    (eq : 2 * (10 : ℚ)^38 * (10 : ℚ)^s - 1 = 2 * |q| * (10 : ℚ)^s) (rounds : Rounded s q r) :
    |r| = (10 : ℚ)^38 ∧ Overflows s q := by
  refine ⟨?_, (operation_overflow_threshold s q).2 eq.le⟩
  by_cases nonnegative : 0 ≤ q
  · rw [abs_of_nonneg nonnegative] at eq
    rw [tie_value_of_nonneg s eq rounds, abs_of_nonneg (by positivity)]
  · rw [abs_of_neg (lt_of_not_ge nonnegative)] at eq
    have h := tie_value_of_nonneg s eq (rounded_neg rounds)
    rw [← abs_neg r, h, abs_of_nonneg (by positivity)]

theorem operate_number_below_threshold (target : PowerOperation.OperationTarget)
    {slots : WideSlots}
    {stops : ℕ → Bool} {span : Span} {base exponent : Option Number}
    {scale : DecimalScale} {remaining left : Usize} {n : Number}
    (hs : scale.val ≤ 38) (hr : remaining.val ≤ 2 ^ 20)
    {out : WideSlots}
    (validSlots : ValidSlots slots)
    (run : PowerOperation.operate slots stops span base exponent scale remaining =
      .ok ((.value (some n), left), out)) :
  ValidSlots out ∧ (∃ (b e : Number) (bv ev : StoredValue) (k : ℤ),
        base = some b ∧ exponent = some e ∧ RestatementView.stored b = bv ∧ RestatementView.stored e = ev ∧ value ev = (k : ℚ) ∧
      |k| ≤ 999999999 ∧ (value bv ≠ 0 ∨ 0 < k) ∧
      2 * |value bv ^ k| * (10 : ℚ)^scale.val < 2 * (10 : ℚ)^38 * (10 : ℚ)^scale.val - 1) := by
  obtain ⟨validOut, _, _, b, e, bv, ev, k, baseEq, expEq, rb, re, integer, range, valid, _, within, _⟩ :=
    PowerOperation.operate_returned_number target hs hr validSlots run
  exact ⟨validOut, b, e, bv, ev, k, baseEq, expEq, rb, re, integer, range, valid,
    lt_of_not_ge (fun ge => within ((operation_overflow_threshold _ _).2 ge))⟩

theorem operate_failure_at_threshold (target : PowerOperation.OperationTarget)
    {slots : WideSlots}
    {stops : ℕ → Bool} {span : Span} {scale : DecimalScale} {remaining left : Usize}
    {f : Failure} {b e : Number} {k : ℤ}
    {bView : StoredValue} (read_b : RestatementView.stored b = bView)
    {eView : StoredValue} (read_e : RestatementView.stored e = eView)
    (hs : scale.val ≤ 38) (hr : remaining.val ≤ 2 ^ 20)
    (integer : value eView = (k : ℚ)) (inRange : |k| ≤ 999999999) (valid : value bView ≠ 0 ∨ 0 < k)
    {out : WideSlots}
    (validSlots : ValidSlots slots)
    (run : PowerOperation.operate slots stops span (some b) (some e) scale remaining =
      .ok ((.failure f, left), out)) :
  ValidSlots out ∧ (2 * (10 : ℚ)^38 * (10 : ℚ)^scale.val - 1 ≤ 2 * |value bView ^ k| * (10 : ℚ)^scale.val ∧
      feelite.eval.numeric.range_overflow span (toStr "**") = .ok f) := by
  obtain ⟨validOut, over, diag⟩ :=
    PowerOperation.operate_allowed_failure target read_b read_e hs hr integer inRange valid validSlots run
  exact ⟨validOut, (operation_overflow_threshold _ _).1 over, diag⟩

theorem operate_observed_threshold (target : PowerOperation.OperationTarget)
    {slots : WideSlots}
    {stops : ℕ → Bool} {span : Span} {scale : DecimalScale} {remaining left : Usize}
    {b e : Number} {k : ℤ} {outcome : PowerOperation.Ended}
    {bView : StoredValue} (read_b : RestatementView.stored b = bView)
    {eView : StoredValue} (read_e : RestatementView.stored e = eView)
    (hs : scale.val ≤ 38) (hr : remaining.val ≤ 2 ^ 20)
    (integer : value eView = (k : ℚ)) (inRange : |k| ≤ 999999999) (valid : value bView ≠ 0 ∨ 0 < k)
    {out : WideSlots}
    (validSlots : ValidSlots slots)
    (run : PowerOperation.operate slots stops span (some b) (some e) scale remaining =
      .ok ((outcome, left), out)) :
  ValidSlots out ∧ (match outcome with
    | .value (some _) =>
      2 * |value bView ^ k| * (10 : ℚ)^scale.val < 2 * (10 : ℚ)^38 * (10 : ℚ)^scale.val - 1
    | .failure f =>
      2 * (10 : ℚ)^38 * (10 : ℚ)^scale.val - 1 ≤ 2 * |value bView ^ k| * (10 : ℚ)^scale.val ∧
        feelite.eval.numeric.range_overflow span (toStr "**") = .ok f
    | .value none | .stopped | .limit => True) := by
  have validOut := PowerOperation.operate_preserves_slots validSlots run
  refine ⟨validOut, ?_⟩
  cases outcome with
  | value option =>
    cases option with
    | none => trivial
    | some n =>
      obtain ⟨_, b', e', bv, ev, k', be, ee, rb, re, eq, _, _, threshold⟩ :=
        operate_number_below_threshold target hs hr validSlots run
      cases Option.some.inj be
      cases Option.some.inj ee
      cases rb.symm.trans read_b
      cases re.symm.trans read_e
      have same : k' = k := by exact_mod_cast eq.symm.trans integer
      simpa only [same] using threshold
  | failure f =>
    exact (operate_failure_at_threshold target read_b read_e hs hr integer inRange valid validSlots run).2
  | stopped => trivial
  | limit => trivial

theorem operation_threshold_controls :
    Overflows 0 ((10 : ℚ)^38 - 1/2) ∧
    ¬ Overflows 0 (-((10 : ℚ)^38 - 3/2)) ∧
    Overflows 38 (-((10 : ℚ)^38 - 1/(2*10^38))) ∧
    ¬ Overflows 38 ((10 : ℚ)^38 - 3/(2*10^38)) := by
  simp only [operation_overflow_threshold]
  norm_num

#print axioms operation_overflow_threshold
#print axioms operation_overflow_threshold_tie
#print axioms operate_number_below_threshold
#print axioms operate_failure_at_threshold
#print axioms operate_observed_threshold
#print axioms operation_threshold_controls

end Feelite.RoundedPowerDriver
