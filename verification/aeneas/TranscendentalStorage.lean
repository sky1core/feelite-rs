import DecimalStorage
import ExpLogScalarKernels

namespace Feelite.TranscendentalStorage

open DecimalStorage (Fits)
open TranscendentalIntervalKernelBoundary (grid grid_cert above below)
open TranscendentalIntervalKernelFinal (limit)
open DivisionSpec (decimalValue)

private theorem gap (c : ℤ) :
    10 * c ≤ (grid 36 : ℤ) ∨ (grid 38 : ℤ) + 1 ≤ 10 * c := by
  norm_num [grid]
  omega

theorem separate {x : ℚ} (fit : Fits 76 x) :
    (x : ℝ) ≤ (grid 36 : ℝ) / 10 ^ 75 ∨
    ((grid 38 : ℝ) + 1) / 10 ^ 75 ≤ (x : ℝ) := by
  obtain ⟨c, s, hc, _, rfl⟩ := fit
  rw [Rat.cast_mul, Rat.cast_intCast, Rat.cast_zpow, Rat.cast_ofNat, zpow_neg,
    zpow_natCast, ← div_eq_mul_inv]
  by_cases long : 75 ≤ s
  · left
    have num : c ≤ (grid 36 : ℤ) := by
      have lower := (grid_cert 36 (by decide)).2.2
      omega
    have den : (10 : ℝ) ^ 75 ≤ 10 ^ s := pow_le_pow_right₀ (by norm_num) long
    exact (div_le_div_of_nonneg_right (by exact_mod_cast num) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) den)
  · let z := c * 10 ^ (74 - s)
    have shift : (c : ℝ) / 10 ^ s = (10 * (z : ℝ)) / 10 ^ 75 := by
      have join : (10 : ℝ) ^ 75 = 10 * 10 ^ (74 - s) * 10 ^ s := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega), ← pow_succ']
      rw [join]
      unfold z
      push_cast
      field_simp
    rw [shift, div_le_div_iff_of_pos_right (by positivity),
      div_le_div_iff_of_pos_right (by positivity)]
    exact_mod_cast gap z

private theorem prior {s : ℕ} (hs : s ≤ 38) {x : ℝ} (h : x ≤ (grid s : ℝ) / 10 ^ 75) :
    Real.exp x * 10 ^ s < (↑(10 ^ (38 + s) : ℕ) : ℝ) - 1 / 2 := by
  push_cast
  exact below (grid_cert s hs).1 h

private theorem later {s : ℕ} (hs : s ≤ 38) {x : ℝ} (h : ((grid s : ℝ) + 1) / 10 ^ 75 ≤ x) :
    (↑(10 ^ (38 + s) : ℕ) : ℝ) - 1 / 2 < Real.exp x * 10 ^ s := by
  push_cast
  exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) (above (grid_cert s hs).2.1 hs h)

theorem exp_below {x : ℚ} (fit : Fits 76 x)
    (allowed : Real.exp (x : ℝ) * 10 ^ 38 < (↑(10 ^ 76 : ℕ) : ℝ) - 1 / 2) :
    Real.exp (x : ℝ) * 10 ^ 38 < (↑(10 ^ 76 : ℕ) : ℝ) - 50 := by
  rcases separate fit with lower | higher
  · have h := prior (s := 36) (by decide) lower
    have mult := mul_lt_mul_of_pos_right h (by norm_num : (0 : ℝ) < 100)
    rw [mul_assoc, show (10 : ℝ) ^ 36 * 100 = 10 ^ 38 by norm_num] at mult
    exact mult.trans_eq (by norm_num)
  · exact False.elim (allowed.not_ge (later (s := 38) (by decide) higher).le)

theorem exp_tick {x : ℚ} {s k : ℕ} (hs : s ≤ 38) (fit : Fits 76 x)
    (allowed : Real.exp (x : ℝ) * 10 ^ s < limit s)
    (near : |(k : ℝ) - Real.exp (x : ℝ) * 10 ^ s| ≤ 2) :
    Fits 76 (decimalValue k (-(s : ℤ))) := by
  have ok : Real.exp (x : ℝ) * 10 ^ s < (↑(10 ^ (38 + s) : ℕ) : ℝ) - 1 / 2 := by
    push_cast
    exact allowed
  have margin : Real.exp (x : ℝ) * 10 ^ s < (↑(10 ^ 76 : ℕ) : ℝ) - 50 := by
    rcases hs.eq_or_lt with top | short
    · rw [top] at ok ⊢
      exact exp_below fit ok
    · have size := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 38 + s ≤ 75)
      have h : (↑(10 ^ (38+s) : ℕ) : ℝ) ≤ (↑(10 ^ 75 : ℕ) : ℝ) := Nat.cast_le.mpr size
      exact ok.trans_le ((sub_le_self _ (by norm_num)).trans (h.trans (by norm_num)))
  have bound : (k : ℝ) < (↑(10 ^ 76 : ℕ) : ℝ) := by
    have diff := (abs_le.mp near).2
    linarith only [margin, diff]
  have small := Nat.cast_lt.mp bound
  rw [DivisionProof.decimalValue_eq]
  exact ⟨k, s, by simpa only [Int.natAbs_natCast] using small, by omega, rfl⟩

private theorem positive_range {x : ℚ} {d : ℕ} (valid : Fits d x) (pos : 0 < x) :
    ((10 : ℝ) ^ d)⁻¹ ≤ (x : ℝ) ∧ (x : ℝ) ≤ (10 : ℝ) ^ d := by
  obtain ⟨n, hn⟩ := DecimalStorage.grid valid
  have positive : (0 : ℚ) < n := hn ▸ mul_pos pos (by positivity)
  have one : 1 ≤ n := by
    have p : 0 < n := by exact_mod_cast positive
    omega
  have lo : ((10 : ℚ) ^ d)⁻¹ ≤ x := by
    rw [← one_div, div_le_iff₀ (by positivity), hn]
    exact_mod_cast one
  have hi := (le_abs_self x).trans (DecimalStorage.magnitude_lt valid).le
  have low : (↑(((10 : ℚ) ^ d)⁻¹) : ℝ) ≤ (x : ℝ) := Rat.cast_le.mpr lo
  have high : (x : ℝ) ≤ (↑((10 : ℚ) ^ d) : ℝ) := Rat.cast_le.mpr hi
  push_cast at low high
  exact ⟨low, high⟩

theorem log_magnitude {x : ℚ} {d : ℕ} (valid : Fits d x) (pos : 0 < x) :
    |Real.log (x : ℝ)| ≤ (d : ℝ) * 9 := by
  obtain ⟨lo, hi⟩ := positive_range valid pos
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
  have limit := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d)
  norm_num at limit
  have low := Real.log_le_log (by positivity) lo
  have high := Real.log_le_log (by positivity) hi
  rw [Real.log_inv, Real.log_pow] at low
  rw [Real.log_pow] at high
  exact abs_le.mpr ⟨(neg_le_neg limit).trans low, high.trans limit⟩

theorem log_tick {x : ℚ} {s : ℕ} {k : ℤ} (hs : s ≤ 38) (fit : Fits 76 x) (pos : 0 < x)
    (near : |(k : ℝ) - Real.log (x : ℝ) * 10 ^ s| ≤ 2) :
    Fits 76 (decimalValue k (-(s : ℤ))) := by
  have size : (10 : ℝ) ^ s ≤ 10 ^ 38 := pow_le_pow_right₀ (by norm_num) hs
  have h : |Real.log (x : ℝ) * 10 ^ s| ≤ (76 : ℝ) * 9 * 10 ^ 38 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 10 ^ s)]
    have bound := log_magnitude fit pos
    norm_num at bound
    exact mul_le_mul (by norm_num; exact bound) size (by positivity) (by norm_num)
  have small : |(k : ℝ)| < (↑(10 ^ 76 : ℕ) : ℝ) := by
    have tri := abs_sub_le (k : ℝ) (Real.log (x : ℝ) * 10 ^ s) 0
    rw [sub_zero, sub_zero] at tri
    exact lt_of_le_of_lt (tri.trans (add_le_add near h)) (by norm_num)
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at small
  rw [DivisionProof.decimalValue_eq]
  exact ⟨k, s, Nat.cast_lt.mp small, by omega, rfl⟩

open Aeneas Aeneas.Std
open DivisionSpec (FixedExactDecimal coefficientValue exactValue)
open ExpLogScalarKernels (ExpPremises LogPremises)
open feelite_decnum
open feelite_decnum.fixed_exp_log (decimal_exp decimal_log)
open private positive from ExpLogExactness

theorem exp_result (arithmetic : ExpPremises)
    (x : FixedExactDecimal) (s : DecimalScale) (hs : s.val ≤ 38)
    (fit : Fits 76 (exactValue x)) :
    ExpLogAccuracySpec.ExpContract x s ∧
    (decimal_exp x s = .ok (.Err .MagnitudeOverflow) ↔ limit s.val ≤ TranscendentalIntervalKernelFinal.ticks x s.val) ∧
    ((∃ v, decimal_exp x s = .ok (.Ok v) ∧ Fits 76 (exactValue v)) ↔ TranscendentalIntervalKernelFinal.ticks x s.val < limit s.val) := by
  have contract := ExpLogScalarKernels.expKernelContract arithmetic x s hs
  refine ⟨contract, ?_⟩
  obtain ⟨r, run, result⟩ := contract
  cases r with
  | Err e =>
    obtain ⟨kind, high⟩ := result
    subst e
    refine ⟨iff_of_true run high, iff_of_false ?_ (not_lt.mpr high)⟩
    rintro ⟨v, ok, _⟩
    rw [run, Result.ok.injEq] at ok
    cases ok
  | Ok v =>
    obtain ⟨low, k, val, _, near⟩ := result
    have valid : Fits 76 (exactValue v) := by
      rw [val]
      exact exp_tick hs fit low near
    refine ⟨iff_of_false ?_ low.not_ge,
      iff_of_true ⟨v, run, valid⟩ low⟩
    intro err
    rw [run, Result.ok.injEq] at err
    cases err

theorem log_result (arithmetic : LogPremises)
    (x : FixedExactDecimal) (s : DecimalScale) (hs : s.val ≤ 38)
    (fit : Fits 76 (exactValue x)) (nonzero : coefficientValue x.coefficient ≠ 0)
    (sign : x.negative = false) :
    ExpLogAccuracySpec.LogContract x s ∧
    ∃ v, decimal_log x s = .ok v ∧ Fits 76 (exactValue v) := by
  have contract := ExpLogScalarKernels.logKernelContract arithmetic x s nonzero sign hs
  refine ⟨contract, ?_⟩
  obtain ⟨v, run, k, val, _, near, _⟩ := contract
  have valid : Fits 76 (exactValue v) := by
    rw [val]
    exact log_tick hs fit (positive x nonzero sign) near
  exact ⟨v, run, valid⟩

end Feelite.TranscendentalStorage

#print axioms Feelite.TranscendentalStorage.separate
#print axioms Feelite.TranscendentalStorage.exp_below
#print axioms Feelite.TranscendentalStorage.exp_tick
#print axioms Feelite.TranscendentalStorage.log_magnitude
#print axioms Feelite.TranscendentalStorage.log_tick
#print axioms Feelite.TranscendentalStorage.exp_result
#print axioms Feelite.TranscendentalStorage.log_result
