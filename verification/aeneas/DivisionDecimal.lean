import DivisionNormalize
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Feelite.DivisionProof

open Aeneas Aeneas.Std
open Feelite.DivisionSpec Feelite.DivisionCorePremises

private theorem dvd_log2_power {d k : Nat} (hd : d ≠ 0) (h : d ∣ 10 ^ k) :
    d ∣ 10 ^ d.log2 := by
  have hten : (10 : Nat) ≠ 0 := by decide
  have le := (Nat.factorization_le_iff_dvd hd (pow_ne_zero _ hten)).2 h
  apply (Nat.factorization_le_iff_dvd hd (pow_ne_zero _ hten)).1
  rw [Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · by_cases hpt : (10 : Nat).factorization p = 0
    · have hzero : d.factorization p ≤ 0 := by
        have h := le p
        rwa [Nat.factorization_pow, Finsupp.smul_apply, hpt, smul_zero] at h
      exact hzero.trans (Nat.zero_le _)
    · have hdiv := (hp.pow_dvd_iff_le_factorization hd).2
        (le_rfl : d.factorization p ≤ d.factorization p)
      have hpow := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hdiv
      have hlog : d.factorization p ≤ d.log2 := (Nat.le_log2 hd).2
        ((Nat.pow_le_pow_left hp.two_le _).trans hpow)
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact hlog.trans (by
        simpa using Nat.mul_le_mul_left d.log2 (Nat.pos_of_ne_zero hpt))
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

theorem finite_iff_decimal (q : ℚ) :
    FiniteDecimal q ↔ ∃ c e : Int, decimalValue c e = q := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨q.num * (m : Int), -(q.den.log2 : Int), ?_⟩
    have hq := Rat.num_div_den q
    have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have hp : (10 : ℚ) ^ q.den.log2 = (q.den : ℚ) * (m : ℚ) := by
      exact_mod_cast hm
    have h10 : (10 : ℚ) ^ q.den.log2 ≠ 0 := pow_ne_zero _ (by decide)
    have hmp : (m : ℚ) ≠ 0 := by
      intro hz
      exact h10 (by simp [hp, hz])
    calc
      _ = (q.num : ℚ) / (q.den : ℚ) := by
        rw [decimalValue_eq, zpow_neg, zpow_natCast, hp, Int.cast_mul, Int.cast_natCast]
        field_simp
      _ = q := hq
  · rintro ⟨c, e, rfl⟩
    have divides : ∃ k : Nat, (decimalValue c e).den ∣ 10 ^ k := by
      by_cases h : 0 ≤ e
      · have hz : (10 : ℚ) ^ e = ((10 ^ e.toNat : Nat) : ℚ) := by
          conv_lhs => rw [← Int.toNat_of_nonneg h, zpow_natCast]
          norm_cast
        refine ⟨e.toNat, ?_⟩
        rw [decimalValue_eq, hz, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
        exact one_dvd _
      · let k := (-e).toNat
        have he : e = -(k : Int) := by dsimp [k]; omega
        have hpow : (10 : ℚ) ^ k = ((10 ^ k : Nat) : ℚ) := by norm_cast
        refine ⟨k, ?_⟩
        rw [decimalValue_eq, he, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
          hpow, ← Int.cast_natCast, Rat.intCast_div_eq_divInt]
        exact Int.ofNat_dvd.mp (Rat.den_dvd c (↑(10 ^ k : Nat)))
    obtain ⟨k, hk⟩ := divides
    exact dvd_log2_power (Rat.den_nz _) hk

theorem coefficient_at_finer_exponent {c d e f : Int} (h : e ≤ f)
    (equal : decimalValue c e = decimalValue d f) :
    c = d * 10 ^ (f - e).toNat := by
  have gap : ((f - e).toNat : Int) = f - e := Int.toNat_of_nonneg (by omega)
  have ten : (10 : ℚ) ≠ 0 := by decide
  have shift : (10 : ℚ) ^ f = (10 : ℚ) ^ ((f - e).toNat : Int) * (10 : ℚ) ^ e := by
    rw [← zpow_add₀ ten, gap, show f - e + e = f by omega]
  rw [decimalValue_eq, decimalValue_eq, shift, ← mul_assoc, zpow_natCast] at equal
  have canceled := mul_right_cancel₀ (zpow_ne_zero e ten) equal
  exact_mod_cast canceled

theorem too_wide_without_trailing_zero {c e : Int}
    (tooWide : capacity ≤ c.natAbs) (normalized : ¬ (10 : Int) ∣ c) :
    ¬ FitsStorage (decimalValue c e) := by
  rintro ⟨d, f, width, _, equal⟩
  by_cases coarser : e < f
  · have shifted := coefficient_at_finer_exponent (Int.le_of_lt coarser) equal.symm
    have gap : 0 < (f - e).toNat := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt gap)
    rw [hk, pow_succ, ← mul_assoc] at shifted
    exact normalized ⟨d * 10 ^ k, by rw [shifted, mul_comm]⟩
  · have shifted := coefficient_at_finer_exponent (Int.le_of_not_gt coarser) equal
    have hv := congrArg Int.natAbs shifted
    rw [Int.natAbs_mul, Int.natAbs_pow] at hv
    have more := Nat.le_mul_of_pos_right c.natAbs
      (pow_pos (by decide : 0 < (10 : Int).natAbs) (e - f).toNat)
    change d.natAbs < capacity at width
    omega

theorem quotient_value (a b : FixedExactDecimal) :
    exactValue a / exactValue b =
      (if a.negative != b.negative then -(1 : ℚ) else 1) *
        ((coefficientValue a.coefficient : ℚ) / (coefficientValue b.coefficient : ℚ)) *
        (10 : ℚ) ^ (a.exponent.val - b.exponent.val) := by
  have hz : (10 : ℚ) ≠ 0 := by decide
  unfold exactValue
  rw [decimalValue_eq, decimalValue_eq, zpow_sub₀ hz, mul_div_mul_comm]
  cases a.negative <;> cases b.negative <;> simp [neg_div, div_neg, neg_mul]

end Feelite.DivisionProof
