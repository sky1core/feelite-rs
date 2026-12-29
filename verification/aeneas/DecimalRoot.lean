import DecimalSumSpan
import SampleRatioLeaves

namespace Feelite.DecimalRoot

open Aeneas Aeneas.Std
open DecimalStorage (Fits)
open DivisionSpec (FixedExactDecimal exactValue decimalValue)
open feelite_decnum

theorem tick {s k : ℕ} (hs : s ≤ 38) (hk : k ≤ 10 ^ (38 + s)) :
    Fits 76 (decimalValue k (-(s : ℤ))) := by
  rw [DivisionProof.decimalValue_eq]
  rcases hk.eq_or_lt with eq | lt
  · rw [eq, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_assoc,
      zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity), mul_one]
    exact ⟨10 ^ 38, 0, by decide, by decide, by norm_num⟩
  · refine ⟨k, s, ?_, by omega, rfl⟩
    simpa only [Int.natAbs_natCast] using lt.trans_le (Nat.pow_le_pow_right
      (by decide : 0 < 10) (show 38 + s ≤ 76 by omega))

private theorem root_bound {q : ℚ} {a b s : ℕ} (hb : 0 < b) (fits : Fits 76 q)
    (eq : (a : ℚ) / b * ((10 : ℚ) ^ (-(s : ℤ))) ^ 2 = q) :
    a < b * (10 ^ (38 + s)) ^ 2 := by
  have h := (le_abs_self q).trans_lt (DecimalStorage.magnitude_lt fits)
  rw [← eq, zpow_neg, zpow_natCast, inv_pow, ← div_eq_mul_inv,
    div_lt_iff₀ (by positivity), div_lt_iff₀ (by positivity)] at h
  have bound : a < 10 ^ 76 * (10 ^ s) ^ 2 * b := by exact_mod_cast h
  rwa [pow_add, mul_pow, ← pow_mul, mul_comm b]

theorem fits_range {q : ℚ} {a b s : ℕ} (hs : s ≤ 38) (hb : 0 < b) (fits : Fits 76 q)
    (eq : (a : ℚ) / b * ((10 : ℚ) ^ (-(s : ℤ))) ^ 2 = q) :
    ¬ SampleRatioCompose.outsideRange a b := by
  have h := (le_abs_self q).trans (DecimalStorage.magnitude_le fits)
  rw [← eq, zpow_neg, zpow_natCast, inv_pow, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)] at h
  have bound : a ≤ (10 ^ 76 - 1) * (10 ^ s) ^ 2 * b := by
    exact_mod_cast (show (a : ℚ) ≤ ((10 ^ 76 - 1 : ℕ) : ℚ) * (10 ^ s) ^ 2 * b from by
      rw [Nat.cast_sub (by decide), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      exact h)
  have small : (10 : ℕ) ^ s ≤ 10 ^ 38 := Nat.pow_le_pow_right (by decide) hs
  have limit : 4 * ((10 ^ 76 - 1) * (10 ^ 38) ^ 2) < (2 * 10 ^ 76 - 1 : Nat) ^ 2 := by decide
  have upper := bound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left small 2)))
  have top := Nat.mul_lt_mul_of_pos_left limit hb
  rw [mul_comm b, Nat.mul_assoc] at top
  exact fun large => (lt_of_le_of_lt (Nat.mul_le_mul_left 4 upper) top).not_ge large.2

private theorem candidate {a b m : ℕ} (h : a < b * m ^ 2) :
    ∃ k ≤ m, SquareRootScaleGridSpec.Within a b k := by
  have ex : ∃ k : ℕ, a < b * k ^ 2 := ⟨m, h⟩
  let k := Nat.find ex
  refine ⟨k, Nat.find_min' ex h, ?_, ?_⟩
  · by_cases z : k = 0
    · simp [z]
    exact le_of_not_gt (Nat.find_min ex (show k - 2 < k by omega))
  · exact (Nat.find_spec ex).le.trans
      (Nat.mul_le_mul_left b (Nat.pow_le_pow_left (Nat.le_add_right k 2) 2))

theorem success_below {a b m : ℕ} {e : ℤ} {out : RootOutcome.Outcome}
    (h : a < b * m ^ 2) (fits : ∀ k ≤ m, DivisionSpec.FitsStorage (decimalValue k e))
    (correct : SampleRatioSpec.Correct a b e out) :
    ∃ v, out = .Ok v ∧ (SquareRootStorageDecisionSpec.FiniteRoot a b →
      ∃ k ≤ m, exactValue v = decimalValue k e) := by
  by_cases finite : SquareRootStorageDecisionSpec.FiniteRoot a b
  · obtain ⟨k, nearest, stored⟩ := correct.1 finite
    have le : k ≤ m := by
      by_contra! gt
      have previous := nearest.2.1 (Nat.zero_le _ |>.trans_lt gt)
      have compare := Nat.mul_le_mul_left b (Nat.pow_le_pow_left
        (show 2 * m ≤ 2 * k - 1 by omega) 2)
      rw [mul_pow, ← mul_assoc, Nat.mul_comm b, mul_assoc] at compare
      exact (Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 4)).not_ge
        (compare.trans previous)
    cases out with
    | Ok v => exact ⟨v, rfl, fun _ => ⟨k, le, stored⟩⟩
    | Err err =>
      cases err
      exact False.elim (stored (fits k le))
  · cases out with
    | Ok v => exact ⟨v, rfl, fun f => (finite f).elim⟩
    | Err err =>
      cases err
      obtain ⟨k, le, within⟩ := candidate h
      exact False.elim (correct.2 finite k within (fits k le))

theorem success {q : ℚ} {a b s : ℕ} {out : RootOutcome.Outcome}
    (hs : s ≤ 38) (hb : 0 < b) (fits : Fits 76 q)
    (eq : (a : ℚ) / b * ((10 : ℚ) ^ (-(s : ℤ))) ^ 2 = q)
    (correct : SampleRatioSpec.Correct a b (-(s : ℤ)) out) :
    ∃ v, out = .Ok v ∧ (SquareRootStorageDecisionSpec.FiniteRoot a b → Fits 76 (exactValue v)) := by
  have h := root_bound hb fits eq
  obtain ⟨v, call, stored⟩ :=
    success_below h (fun _ le => DecimalSum.machine_fits (tick hs le)) correct
  refine ⟨v, call, ?_⟩
  intro finite
  obtain ⟨k, le, value⟩ := stored finite
  rw [value]
  exact tick hs le

theorem nearest_below_range {a b k : ℕ} (pos : 0 < b)
    (nearest : SquareRootMidpointSpec.Nearest a b k) (off : ¬ SampleRatioCompose.onGrid a b)
    (inside : ¬ SampleRatioCompose.outsideRange a b) : k < 10 ^ 76 :=
  Nat.lt_of_not_ge (fun large =>
    inside ((SampleRatioCompose.range_iff pos nearest).mpr ⟨off, large⟩))

def RootTarget : Prop :=
  SampleRatioLeaves.Arithmetic →
  (∀ (b : Bool) (v : FixedExactDecimal),
    core.bool.Bool.then_some b v = .ok (if b then some v else none)) →
  ∀ (x : FixedExactDecimal) (scale : DecimalScale), scale.val ≤ 38 →
    Fits 76 (exactValue x) → 0 ≤ exactValue x →
    ∃ input reduced v, fixed_sqrt.NonnegativeRadicand.new x = .ok (some input) ∧
      fixed_sqrt.NonnegativeRadicand.without_padding input = .ok reduced ∧
      fixed_sqrt.decimal_sqrt reduced scale = .ok (.Ok v) ∧ Fits 76 (exactValue v) ∧
      ∃ a b : ℕ, 0 < b ∧
        (a : ℚ) / b * ((10 : ℚ) ^ (-(scale.val : ℤ))) ^ 2 = exactValue x ∧
        SampleRatioSpec.Correct a b (-(scale.val : ℤ)) (.Ok v)

theorem root : RootTarget := by
  intro arithmetic someFn x scale hs fits pos
  have p := SampleRatioLeaves.premises arithmetic
  obtain ⟨input, call, result⟩ :=
    DecimalSqrt.traced_boundary ⟨p, MeanGrouping.padding arithmetic.shared, someFn⟩ x scale hs fits
  cases input with
  | none => exact False.elim (pos.not_gt result)
  | some y =>
    obtain ⟨_, reduced, out, stripped, run, a, b, hb, eq, traced⟩ := result
    have inside := fits_range hs hb fits eq
    obtain ⟨correct, nearest⟩ := traced.2 inside
    have stored : ∃ v, out = .Ok v ∧ Fits 76 (exactValue v) := by
      by_cases finite : SquareRootStorageDecisionSpec.FiniteRoot a b
      · obtain ⟨v, call, fit⟩ := success hs hb fits eq correct
        exact ⟨v, call, fit finite⟩
      · obtain ⟨k, v, call, near, value⟩ := nearest finite
        have off : ¬ SampleRatioCompose.onGrid a b := by
          rintro ⟨j, eq⟩
          exact finite ⟨0, j, by simpa using eq⟩
        have bound := nearest_below_range hb near off inside
        rw [DivisionProof.decimalValue_eq, Int.cast_natCast] at value
        exact ⟨v, call, k, scale.val, by simpa using bound, by omega, value⟩
    obtain ⟨v, rfl, fit⟩ := stored
    exact ⟨y, reduced, v, call, stripped, run, fit, a, b, hb, eq, correct⟩

#print axioms nearest_below_range
#print axioms root

end Feelite.DecimalRoot
