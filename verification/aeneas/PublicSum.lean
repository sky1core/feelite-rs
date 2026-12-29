import DecimalSum
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.List

namespace Feelite.PublicSum

open Aeneas Aeneas.Std
open DecimalStorage (Fits)
open SumGroupsSpec (Group kept)
open SumBandFoldSpec (total)
open DivisionSpec (exactValue FitsStorage)

private theorem fits_stored {q : ℚ} (h : Fits 38 q) : Fits 76 q := by
  obtain ⟨m, s, lim, prec, rep⟩ := h
  exact ⟨m, s, lim.trans (by decide), by omega, rep⟩

def Within (limit : ℕ) (a : ℤ) : Prop :=
  ∃ k : ℕ, k ≤ 7 ∧ (10 : ℤ) ^ k ∣ a ∧ a.natAbs < limit * 10 ^ k

private theorem decimal_grid {xs : Group} (publicValues : ∀ x ∈ xs, Fits 38 (exactValue x)) :
    ∃ a : ℤ, total xs * 10 ^ 38 = a := by
  induction xs with
  | nil => exact ⟨0, by simp [total]⟩
  | cons x xs ih =>
    obtain ⟨hx, htail⟩ := List.forall_mem_cons.mp publicValues
    obtain ⟨a, ha⟩ := DecimalStorage.grid hx
    obtain ⟨b, hb⟩ := ih htail
    refine ⟨a + b, ?_⟩
    rw [show total (x :: xs) = exactValue x + total xs by simp [total],
      add_mul, ha, hb, Int.cast_add]

theorem grid {xs : Group} (size : xs.length ≤ 2 ^ 20)
    (publicValues : ∀ x ∈ xs, Fits 38 (exactValue x)) :
    ∃ a : ℤ, total xs * 10 ^ 38 = a ∧ a.natAbs < 10 ^ 83 := by
  obtain ⟨a, eq⟩ := decimal_grid publicValues
  refine ⟨a, eq, ?_⟩
  have count : (xs.length : ℚ) ≤ 2 ^ 20 := by exact_mod_cast size
  have each : ∀ q ∈ xs.map exactValue, |q| ≤ (10 ^ 38 - 1 : ℚ) := by
    intro q h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact DecimalStorage.magnitude_le (publicValues x hx)
  have lo := List.length_nsmul_le_sum (xs.map exactValue) (-(10 ^ 38 - 1 : ℚ))
    (fun q h => (abs_le.mp (each q h)).1)
  have hi := List.sum_le_length_nsmul (xs.map exactValue) (10 ^ 38 - 1 : ℚ)
    (fun q h => (abs_le.mp (each q h)).2)
  have withinCount : |total xs| ≤ (10 ^ 38 - 1 : ℚ) * xs.length := by
    apply abs_le.mpr
    constructor
    · simpa only [total, List.length_map, nsmul_eq_mul, mul_neg, mul_comm] using lo
    · simpa only [total, List.length_map, nsmul_eq_mul, mul_comm] using hi
  have mag : |total xs| ≤ (10 ^ 38 - 1 : ℚ) * 2 ^ 20 :=
    withinCount.trans (mul_le_mul_of_nonneg_left count (by norm_num))
  have bound : |(a : ℚ)| < 10 ^ 83 := by
    rw [← eq, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 10 ^ 38)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right mag (by positivity)) (by norm_num)
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at bound
  exact_mod_cast bound

private theorem within {a b t : ℤ} {limit : ℕ}
    (small : a.natAbs < 10 ^ 83) (wide : 10 ^ 76 ≤ limit)
    (fits : b.natAbs < limit) (eq : (a : ℚ) = b * (10 : ℚ) ^ t) :
    Within limit a := by
  rcases le_total 0 t with nonneg | nonpos
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le nonneg
    rw [zpow_natCast] at eq
    have parts : a = b * (10 : ℤ) ^ i := by exact_mod_cast eq
    refine ⟨min 7 i, min_le_left .., ?_, ?_⟩
    · rw [parts]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (min_le_right ..)) _
    rcases le_total i 7 with h | h
    · rw [min_eq_right h, parts, Int.natAbs_mul, Int.natAbs_pow]
      exact Nat.mul_lt_mul_of_pos_right fits (Nat.pow_pos (by decide))
    · rw [min_eq_left h]
      exact small.trans_le (Nat.mul_le_mul_right (10 ^ 7) wide)
  · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr nonpos)
    have exp : t = -(i : ℤ) := by omega
    rw [exp, zpow_neg, zpow_natCast, ← div_eq_mul_inv] at eq
    have parts : a * (10 : ℤ) ^ i = b := by
      exact_mod_cast (eq_div_iff (by positivity)).mp eq
    rw [← parts, Int.natAbs_mul, Int.natAbs_pow] at fits
    refine ⟨0, by decide, by simp, ?_⟩
    rw [pow_zero, mul_one]
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) fits

private theorem represented {q : ℚ} {a : ℤ} {limit : ℕ}
    (gridEq : q * 10 ^ 38 = a) (h : Within limit a) :
    ∃ (b : ℤ) (s : ℕ), b.natAbs < limit ∧ s ≤ 38 ∧ q = b * (10 : ℚ) ^ (-(s : ℤ)) := by
  obtain ⟨k, hk, ⟨b, rfl⟩, lt⟩ := h
  rw [Int.natAbs_mul, Int.natAbs_pow, mul_comm] at lt
  have bound : b.natAbs * 10 ^ k < limit * 10 ^ k := lt
  refine ⟨b, 38 - k, (Nat.mul_lt_mul_right (Nat.pow_pos (by decide))).mp bound, by omega, ?_⟩
  apply mul_right_cancel₀ (by positivity : (10 : ℚ) ^ 38 ≠ 0)
  rw [gridEq, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_assoc,
    ← zpow_natCast (10 : ℚ) 38, ← zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0),
    show -((38 - k : ℕ) : ℤ) + (38 : ℕ) = (k : ℤ) by omega, zpow_natCast, mul_comm]

private theorem applies {q : ℚ} {a b e : ℤ} {limit : ℕ}
    (gridEq : q * 10 ^ 38 = a) (small : a.natAbs < 10 ^ 83)
    (wide : 10 ^ 76 ≤ limit) (fits : b.natAbs < limit) (eq : q = b * (10 : ℚ) ^ e) :
    Within limit a := by
  refine within (t := e + 38) small wide fits ?_
  rw [← gridEq, eq, zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0), mul_assoc]
  norm_num

theorem criteria {q : ℚ} {a : ℤ} (gridEq : q * 10 ^ 38 = a) (small : a.natAbs < 10 ^ 83) :
    (Fits 76 q ↔ Within (10 ^ 76) a) ∧ (FitsStorage q ↔ Within (2 ^ 256) a) := by
  constructor
  · constructor
    · rintro ⟨c, s, fits, _, eq⟩
      exact applies gridEq small le_rfl fits eq
    · intro h
      obtain ⟨b, s, fits, hs, eq⟩ := represented gridEq h
      exact ⟨b, s, fits, by omega, eq⟩
  · constructor
    · rintro ⟨c, e, fits, _, eq⟩
      rw [DivisionProof.decimalValue_eq] at eq
      exact applies gridEq small (by decide) fits eq.symm
    · intro h
      obtain ⟨b, s, fits, hs, eq⟩ := represented gridEq h
      exact ⟨b, -(s : ℤ), fits, by unfold DivisionSpec.FitsI64; omega,
        (DivisionProof.decimalValue_eq ..).trans eq.symm⟩

open private reduced_bounds_at converted_fits from DecimalSumSpan
open feelite_decnum.fixed_exact.normalized (separated_fixed_sum_cannot_fit)

theorem one_band {xs ys zs : Group} {gs os}
    (publicValues : ∀ x ∈ xs, Fits 38 (exactValue x))
    (ready : SumSpanRejectionSpec.Ready xs ys zs gs os) (pair : SumSpanRejectionSpec.PairCall zs (total xs)) :
    (∀ z ∈ zs, -38 ≤ z.exponent.val ∧ z.exponent.val < 38) ∧
    gs.length ≤ 1 ∧ (kept os).length ≤ 1 ∧
    ∀ x y, zs = [x, y] → ∃ k, SumSpanRejectionSpec.Gap x.exponent y.exponent k ∧
      k.val ≤ 75 ∧ separated_fixed_sum_cannot_fit k = .ok false := by
  obtain ⟨conv, order, part, outputs⟩ := ready
  obtain ⟨_, _, reduced⟩ := SumGroups.terms_correct xs ys zs conv order
  have bounds : ∀ z ∈ zs, -38 ≤ z.exponent.val ∧ z.exponent.val < 38 := by
    intro z hz
    have mem := (List.mem_filter.mp (order.1.mem_iff.mp hz)).1
    exact reduced_bounds_at (by rw [I64.max_eq]; decide) z (reduced z hz)
      (converted_fits conv publicValues z mem)
  have short : gs.length ≤ 1 := by
    rcases gs with _ | ⟨g, _ | ⟨h, rest⟩⟩
    · simp
    · simp
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (part.2.1 g List.mem_cons_self).1
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (part.2.1 h (by simp)).1
    have gap := (List.pairwise_cons.mp part.2.2).1 h (by simp) x hx y hy
    rw [← part.1] at bounds
    have low := bounds x (List.mem_flatten.mpr ⟨g, by simp, hx⟩)
    have high := bounds y (List.mem_flatten.mpr ⟨h, by simp, hy⟩)
    omega
  have len : (kept os).length ≤ os.length := List.length_filter_le ..
  refine ⟨bounds, short, len.trans (outputs.length_eq ▸ short), ?_⟩
  intro x y eq
  obtain ⟨k, hit, gap, call, criterion, _⟩ := pair x y eq
  rw [eq] at bounds
  have low := bounds x (by simp)
  have high := bounds y (by simp)
  have exactGap := gap.exact
  refine ⟨k, gap, by omega, ?_⟩
  cases hit
  · exact call
  · have ge := criterion.mp rfl
    omega

theorem outcomes (groups : SumGroupsSpec.Contracts) (p : MeanKernelSpec.Premises)
    (view : MeanFinish.Scratch)
    (xs : Group) (size : xs.length ≤ 2 ^ 20) (publicValues : ∀ x ∈ xs, Fits 38 (exactValue x)) :
    ∃ a : ℤ, total xs * 10 ^ 38 = a ∧ a.natAbs < 10 ^ 83 ∧
      (Fits 76 (total xs) ↔ Within (10 ^ 76) a) ∧
      (∃ ys zs gs os, SumSpanRejectionSpec.Ready xs ys zs gs os) ∧
      ∀ ys zs gs os, SumSpanRejectionSpec.Ready xs ys zs gs os →
        gs.length ≤ 1 ∧ (kept os).length ≤ 1 ∧
        (∀ x y, zs = [x, y] → ∃ k, SumSpanRejectionSpec.Gap x.exponent y.exponent k ∧
          k.val ≤ 75 ∧ separated_fixed_sum_cannot_fit k = .ok false) ∧
        let run := SumAcrossBandsSpec.Run ((kept os).headD SumBandFoldSpec.zero) (kept os).tail
        (∃ last, run last) ∧ ∀ last, run last →
          ∃ r, feelite_decnum.wide.mean.store_sum last = .ok r ∧
            let raw : DivisionCorePremises.NormalizeResult := match r with
              | .Ok d => .Ok (.Wide d)
              | .Err e => .Err e
            StoredResultSpec.Stored (total xs) raw ∧
            ((∃ v, r = .Ok v) ↔ Within (2 ^ 256) a) ∧
            (r = .Err .Unrepresentable ↔ ¬ Within (2 ^ 256) a) ∧
            (¬ DecimalSum.Required (total xs) raw ↔
              Within (2 ^ 256) a ∧ ¬ Within (10 ^ 76) a) := by
  obtain ⟨a, eq, small⟩ := grid size publicValues
  obtain ⟨digits, capacity⟩ := criteria eq small
  have valid : ∀ x ∈ xs, Fits 76 (exactValue x) := fun x hx => fits_stored (publicValues x hx)
  obtain ⟨existsReady, all⟩ := DecimalSum.paths groups p view xs size valid
  refine ⟨a, eq, small, digits, existsReady, ?_⟩
  intro ys zs gs os ready
  obtain ⟨pair, _, run, stored⟩ := all ys zs gs os ready
  obtain ⟨_, bands, live, test⟩ := one_band publicValues ready pair
  refine ⟨bands, live, test, run, ?_⟩
  intro last step
  obtain ⟨r, call, result, required⟩ := stored last step
  rw [capacity, digits] at required
  refine ⟨r, call, result, ?_, ?_, (not_congr required).trans not_imp⟩
  · rw [← capacity]
    constructor
    · rintro ⟨v, rfl⟩
      exact (DivisionProof.stored_iff_fits _).mp ⟨v, result.1⟩
    · intro fits
      cases r with
      | Ok v => exact ⟨v, rfl⟩
      | Err e =>
        cases e
        exact False.elim (result fits)
  · rw [← capacity]
    cases r with
    | Ok v =>
      have fits := (DivisionProof.stored_iff_fits _).mp ⟨v, result.1⟩
      simp [fits]
    | Err e =>
      cases e
      exact ⟨fun _ => result, fun _ => rfl⟩

private theorem copies (n : ℕ) (x y : DivisionSpec.FixedExactDecimal)
    (hx : Fits 38 (exactValue x)) (hy : Fits 38 (exactValue y)) :
    ∃ xs : Group, xs.length = n + 1 ∧ (∀ z ∈ xs, Fits 38 (exactValue z)) ∧
      total xs = exactValue x + n * exactValue y := by
  refine ⟨x :: List.replicate n y, by simp, ?_, ?_⟩
  · intro z hz
    simp only [List.mem_cons, List.mem_replicate] at hz
    rcases hz with rfl | ⟨_, rfl⟩
    · exact hx
    · exact hy
  · simp [total, List.map_replicate, List.sum_replicate, nsmul_eq_mul]

theorem seven_needed :
    ∃ xs : Group, xs.length ≤ 2 ^ 20 ∧ (∀ x ∈ xs, Fits 38 (exactValue x)) ∧
      ∃ a : ℤ, total xs * 10 ^ 38 = a ∧ Within (10 ^ 76) a ∧
        ∀ k : ℕ, a.natAbs < 10 ^ 76 * 10 ^ k → 7 ≤ k := by
  have encode (q : ℚ) (fit : Fits 38 q) : ∃ x, exactValue x = q ∧ Fits 38 (exactValue x) := by
    obtain ⟨x, eq⟩ := (DivisionProof.stored_iff_fits _).mpr (DecimalSum.machine_fits (fits_stored fit))
    exact ⟨x, eq, eq.symm ▸ fit⟩
  obtain ⟨x, hx, vx⟩ := encode (10 ^ 6) ⟨10 ^ 6, 0, by decide, by decide, by norm_num⟩
  obtain ⟨y, hy, vy⟩ := encode (10 ^ 38 - 1) ⟨10 ^ 38 - 1, 0, by decide, by decide, by norm_num⟩
  obtain ⟨xs, len, valid, sum⟩ := copies (10 ^ 6) x y vx vy
  refine ⟨xs, by rw [len]; decide, valid, 10 ^ 82, ?_, ?_, ?_⟩
  · rw [sum, hx, hy]
    norm_num
  · exact ⟨7, by decide, pow_dvd_pow _ (by decide), by decide⟩
  · intro k small
    by_contra! h
    have le := Nat.mul_le_mul_left (10 ^ 76) (Nat.pow_le_pow_right (by decide : 0 < 10)
      (show k ≤ 6 by omega))
    exact (by decide : ¬ ((10 : ℤ) ^ 82).natAbs < 10 ^ 76 * 10 ^ 6) (small.trans_le le)

end Feelite.PublicSum

#print axioms Feelite.PublicSum.grid
#print axioms Feelite.PublicSum.criteria
#print axioms Feelite.PublicSum.one_band
#print axioms Feelite.PublicSum.outcomes
#print axioms Feelite.PublicSum.seven_needed
