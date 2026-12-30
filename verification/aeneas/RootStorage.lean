import PublicDeviation
import DecimalRootCaller
import BoundaryStore

namespace Feelite.RootStorage

open Aeneas Aeneas.Std
open DecimalStorage (Fits)
open DivisionSpec (FixedExactDecimal exactValue decimalValue)
open SquareRootScaleGridSpec (Within)
open private root_bound from DecimalRoot
private theorem integral_square {n s w : Nat} (positive : 0 < s)
    (square : n * s ^ 2 = w ^ 2) : ∃ y : Nat, n = y ^ 2 := by
  have divides : s ^ 2 ∣ w ^ 2 := ⟨n, square.symm.trans (Nat.mul_comm n _)⟩
  obtain ⟨y, factor⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp divides
  refine ⟨y, Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (n := 2) positive) ?_⟩
  calc
    n * s ^ 2 = w ^ 2 := square
    _ = y ^ 2 * s ^ 2 := by rw [factor, mul_pow, Nat.mul_comm]
open feelite_decnum

theorem upper_tick {x : ℚ} {a b s k : ℕ} (hb : 0 < b) (valid : Fits 76 x)
    (eq : (a : ℚ) / b * ((10 : ℚ) ^ (-(s : ℤ))) ^ 2 = x)
    (within : Within a b k) : k ≤ 10 ^ (38 + s) + 1 := by
  have lt := root_bound hb valid eq
  have h : k - 2 < 10 ^ (38 + s) := by
    by_contra! big
    exact lt.not_ge ((Nat.mul_le_mul_left b (Nat.pow_le_pow_left big 2)).trans within.1)
  omega

private theorem top_integer {x : ℚ} (valid : Fits 76 x)
    (low : (10 : ℚ) ^ 76 - 2 < x) : x = (10 : ℚ) ^ 76 - 1 := by
  obtain ⟨c, s, small, _, rfl⟩ := valid
  have upper : c < (10 : ℤ) ^ 76 := by omega
  cases s with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one] at low ⊢
    have lower : (10 : ℤ) ^ 76 - 2 < c := by exact_mod_cast low
    exact_mod_cast (show c = (10 : ℤ) ^ 76 - 1 by omega)
  | succ s =>
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)] at low
    have den : (10 : ℚ) ≤ 10 ^ (s + 1) :=
      (pow_one (10 : ℚ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have lower : (10 : ℚ) ^ 76 < (c : ℚ) :=
      lt_of_le_of_lt ((show (10 : ℚ) ^ 76 ≤ (10 ^ 76 - 2) * 10 by norm_num).trans
        (mul_le_mul_of_nonneg_left den (by norm_num))) low
    exact False.elim ((show (c : ℚ) < 10 ^ 76 by exact_mod_cast upper).not_ge lower.le)

private theorem radicand {a b : ℕ} (hb : 0 < b)
    (eq : (a : ℚ) / b * ((10 : ℚ) ^ (-(38 : ℤ))) ^ 2 = (10 : ℚ) ^ 76 - 1) :
    a = b * ((10 ^ 76 - 1) * 10 ^ 76) := by
  rw [zpow_neg, inv_pow, ← div_eq_mul_inv, div_eq_iff (by norm_num),
    div_eq_iff (by positivity)] at eq
  rw [mul_comm b]
  norm_num at eq ⊢
  exact_mod_cast eq

theorem exception_iff {x : ℚ} {a b s k : ℕ} (hb : 0 < b) (hs : s ≤ 38)
    (valid : Fits 76 x) (eq : (a : ℚ) / b * ((10 : ℚ) ^ (-(s : ℤ))) ^ 2 = x) :
    (Within a b k ∧ ¬ Fits 76 (decimalValue k (-(s : ℤ)))) ↔
      s = 38 ∧ x = (10 : ℚ) ^ 76 - 1 ∧ k = 10 ^ 76 + 1 := by
  constructor
  · rintro ⟨near, bad⟩
    have bound := upper_tick hb valid eq near
    have miss := mt (PublicDeviation.criterion hs (by omega : k ≤ 2 * 10 ^ (38 + s) + 1)).mpr bad
    have scale : s = 38 := by
      by_contra ne
      have edge := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 38 + s ≤ 75)
      exact miss (.inl (by omega))
    subst s
    have index : k = 10 ^ 76 + 1 := by
      have large : 10 ^ 76 ≤ k := Nat.le_of_not_lt (fun h => miss (.inl h))
      have not_eq : k ≠ 10 ^ 76 := by
        rintro rfl
        exact miss (.inr (by decide))
      omega
    refine ⟨rfl, top_integer valid ?_, index⟩
    have lo : b * (10 ^ 76 - 1) ^ 2 ≤ a := by rw [index] at near; exact near.1
    have less : (10 ^ 76 - 2) * (10 ^ 38) ^ 2 * b < a := by
      rw [Nat.mul_comm _ b]
      exact (Nat.mul_lt_mul_of_pos_left (by decide) hb).trans_le lo
    rw [← eq, zpow_neg, zpow_natCast, inv_pow, ← div_eq_mul_inv,
      lt_div_iff₀ (by positivity), lt_div_iff₀ (by positivity)]
    norm_num at less ⊢
    exact_mod_cast less
  · rintro ⟨rfl, rfl, rfl⟩
    have ratio := radicand hb eq
    rw [PublicDeviation.criterion (by decide : 38 ≤ 38) (by decide)]
    constructor
    · rw [ratio]
      exact ⟨Nat.mul_le_mul_left _ (by decide), Nat.mul_le_mul_left _ (by decide)⟩
    · decide

theorem nonfinite {a b : ℕ} (hb : 0 < b)
    (eq : (a : ℚ) / b * ((10 : ℚ) ^ (-(38 : ℤ))) ^ 2 = (10 : ℚ) ^ 76 - 1) :
    ¬ SquareRootStorageDecisionSpec.FiniteRoot a b := by
  rintro ⟨z, w, root⟩
  rw [radicand hb eq, Nat.mul_assoc b] at root
  have h := Nat.eq_of_mul_eq_mul_left hb root
  rw [Nat.mul_assoc, show (10 : ℕ) ^ 76 = (10 ^ 38) ^ 2 by decide, ← mul_pow] at h
  obtain ⟨r, hr⟩ := integral_square (by positivity) h
  by_cases bound : r < 10 ^ 38
  · have le := Nat.pow_le_pow_left (by omega : r ≤ 10 ^ 38 - 1) 2
    omega
  · have le := Nat.pow_le_pow_left (Nat.le_of_not_lt bound) 2
    omega

private theorem maximum_fits : Fits 76 ((10 : ℚ) ^ 76 - 1) :=
  ⟨10 ^ 76 - 1, 0, by decide, by decide, by norm_num⟩

theorem witness :
    ∃ x : FixedExactDecimal, exactValue x = (10 : ℚ) ^ 76 - 1 ∧ Fits 76 (exactValue x) ∧
      ¬ SquareRootStorageDecisionSpec.FiniteRoot ((10 ^ 76 - 1) * 10 ^ 76) 1 ∧
      Within ((10 ^ 76 - 1) * 10 ^ 76) 1 (10 ^ 76 + 1) ∧
      ¬ Fits 76 (decimalValue (10 ^ 76 + 1) (-(38 : ℤ))) := by
  obtain ⟨x, hx⟩ := (DivisionProof.stored_iff_fits _).mpr (DecimalSum.machine_fits maximum_fits)
  have eq : (((10 ^ 76 - 1) * 10 ^ 76 : ℕ) : ℚ) / (1 : ℕ) *
      ((10 : ℚ) ^ (-(38 : ℤ))) ^ 2 = (10 : ℚ) ^ 76 - 1 := by norm_num
  exact ⟨x, hx, hx.symm ▸ maximum_fits, nonfinite (by decide : 0 < (1 : ℕ)) eq,
    (exception_iff (a := (10 ^ 76 - 1) * 10 ^ 76) (b := 1) (s := 38) (k := 10 ^ 76 + 1)
      (by decide) (by decide) maximum_fits eq).mpr ⟨rfl, rfl, rfl⟩⟩

theorem stored_indices {a b k : ℕ} (hb : 0 < b)
    (eq : (a : ℚ) / b * ((10 : ℚ) ^ (-(38 : ℤ))) ^ 2 = (10 : ℚ) ^ 76 - 1)
    (near : Within a b k) (fit : Fits 76 (decimalValue k (-(38 : ℤ)))) :
    10 ^ 76 - 2 ≤ k ∧ k ≤ 10 ^ 76 ∧ ¬ Fits 38 (decimalValue k (-(38 : ℤ))) := by
  have valid := maximum_fits
  have lo : 10 ^ 76 - 2 ≤ k := by
    by_contra! small
    have less : b * (k + 2) ^ 2 < b * ((10 ^ 76 - 1) * 10 ^ 76) := by
      apply Nat.mul_lt_mul_of_pos_left _ hb
      exact (Nat.pow_le_pow_left (by omega : k + 2 ≤ 10 ^ 76 - 1) 2).trans_lt (by decide)
    exact less.not_ge ((radicand hb eq).symm.le.trans near.2)
  have hi : k ≤ 10 ^ 76 := by
    have bound := upper_tick (s := 38) hb valid eq near
    by_contra! large
    have bad := (exception_iff (s := 38) (k := k) hb (by decide) valid eq).mpr
      ⟨rfl, rfl, by omega⟩
    exact bad.2 fit
  refine ⟨lo, hi, ?_⟩
  intro ok
  have small := (le_abs_self _).trans (DecimalStorage.magnitude_le ok)
  rw [DivisionProof.decimalValue_eq, Int.cast_natCast, zpow_neg,
    ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at small
  have lower : ((10 : ℚ) ^ 38 - 1) * 10 ^ (38 : ℤ) < (k : ℚ) := by
    norm_num
    have h : (10 ^ 38 - 1) * 10 ^ 38 < k := by omega
    norm_num at h
    exact_mod_cast h
  exact lower.not_ge small

open RootCall.diagnostic (Span)
open DecimalRootCaller (Classified PublicationReturns)
open RestatementView (stored ValidSlots SelectsNarrow StoreValue Run)
open feelite.number (WideSlots)

private theorem kernelValue (d : FixedExactDecimal) : exactValue d = PublicClassificationSpec.valueOf d := by
  rw [BoundaryCommon.valueOf_eq, DivisionSpec.exactValue, DivisionProof.decimalValue_eq]
  rfl

theorem call (a : SampleRatioLeaves.Arithmetic)
    (someFn : ∀ (b : Bool) (v : FixedExactDecimal),
      core.bool.Bool.then_some b v = .ok (if b then some v else none))
    (domain : (PublicClassificationPremises.StorageContracts PublicClassificationPremises.Contracts True)) (span : Span) (op : Str)
    (x : FixedExactDecimal) (scale : DecimalScale) (hs : scale.val = 38)
    (top : exactValue x = (10 : ℚ) ^ 76 - 1) (slots : WideSlots) (slotsValid : ValidSlots slots) :
  ∃ input v, fixed_sqrt.NonnegativeRadicand.new x = .ok (some input) ∧
      RootCall.eval.builtin_transcendental.sqrt span op input scale = .ok (.Ok v) ∧
      Fits 76 (exactValue v) ∧ ¬ Fits 38 (exactValue v) ∧
      ∃ u d k : ℕ, 0 < d ∧
        (u : ℚ) / d * ((10 : ℚ) ^ (-(38 : ℤ))) ^ 2 = exactValue x ∧
        ¬ SquareRootStorageDecisionSpec.FiniteRoot u d ∧ Within u d k ∧
        10 ^ 76 - 2 ≤ k ∧ k ≤ 10 ^ 76 ∧ exactValue v = decimalValue k (-(38 : ℤ)) ∧
        ((¬ SelectsNarrow v → StoreValue) →
          Run (PublicationReturns slots v) (RootCall.eval.numeric.store slots span op v)
            (fun (r, out) => ValidSlots out ∧ ((SelectsNarrow v ∨ StoreValue) → ∃ n,
                r = .Ok n ∧ (stored n).1 = v ∧
                  DecimalRootCaller.Classified (stored n) ∧ (stored n).2 ≠ .Ok ()))) := by
  have valid : Fits 76 (exactValue x) := top.symm ▸ maximum_fits
  obtain ⟨input, v, make, run, fit, ⟨u, d, pos, ratio, correct⟩, storage⟩ :=
    DecimalRootCaller.sqrt_of_contracts a someFn domain slots span op x scale slotsValid hs.le
      (by rwa [← kernelValue]) (by rw [← kernelValue, top]; norm_num)
  rw [← kernelValue] at fit ratio
  rw [hs] at ratio correct
  have eq := ratio.trans top
  have nonterminating := nonfinite pos eq
  obtain ⟨k, near, value⟩ := correct.2 nonterminating
  change exactValue v = decimalValue k (-(38 : ℤ)) at value
  obtain ⟨lo, hi, bad⟩ := stored_indices pos eq near (by rw [← value]; exact fit)
  rw [← value] at bad
  refine ⟨input, v, make, run, fit, bad, u, d, k, pos, ratio, nonterminating, near, lo, hi, value, ?_⟩
  intro content
  have observed := storage content
  refine ⟨fun out returned => ?_, observed.2⟩
  obtain ⟨slotsValid, _, facts⟩ := observed.1 out returned
  refine ⟨slotsValid, fun content => ?_⟩
  obtain ⟨n, result, numeric, classified⟩ := facts content
  refine ⟨n, result, numeric, classified, fun ok => bad ?_⟩
  have fit38 := classified.2.mp ok
  rwa [numeric, ← kernelValue] at fit38

end Feelite.RootStorage

#print axioms Feelite.RootStorage.upper_tick
#print axioms Feelite.RootStorage.exception_iff
#print axioms Feelite.RootStorage.nonfinite
#print axioms Feelite.RootStorage.witness
#print axioms Feelite.RootStorage.stored_indices
#print axioms Feelite.RootStorage.call
