import DivisionSpec
import DivisionSpecIndependent
import Mathlib.Data.Nat.Factorization.Basic

namespace Feelite.DivisionEquiv

open Aeneas.Std (U64)
open scoped Int

open Aeneas.Std feelite_decnum.fixed_exact.normalized in
theorem into_fixed_eq_toFixed (d : ExactDecimal) :
    ExactDecimal.into_fixed d = .ok (Feelite.DivisionSpec.toFixed d) := by
  cases d with
  | Wide d => rfl
  | Narrow n =>
    let upper : U128 := ⟨n.coefficient.bv >>> 64⟩
    have hshift : (n.coefficient >>> 64#i32) = .ok upper := rfl
    have hupper : upper.val = n.coefficient.val / 2 ^ 64 := by
      change (n.coefficient.bv >>> 64).toNat = _
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      rfl
    have low : UScalar.cast .U64 n.coefficient =
        (⟨BitVec.ofNat 64 (n.coefficient.val % 2 ^ 64)⟩ : U64) := by
      apply (UScalar.eq_equiv _ _).2
      rw [UScalar.cast_val_eq]
      change n.coefficient.val % 2 ^ 64 = (n.coefficient.val % 2 ^ 64) % 2 ^ 64
      exact (Nat.mod_mod ..).symm
    have high : UScalar.cast .U64 upper =
        (⟨BitVec.ofNat 64 (n.coefficient.val / 2 ^ 64)⟩ : U64) := by
      apply (UScalar.eq_equiv _ _).2
      rw [UScalar.cast_val_eq]
      change upper.val % 2 ^ 64 = (n.coefficient.val / 2 ^ 64) % 2 ^ 64
      rw [hupper]
    simp only [ExactDecimal.into_fixed, Feelite.DivisionSpec.toFixed, Aeneas.Std.lift, Aeneas.Std.bind_ok,
      hshift, low, high]

theorem foldr_eq_limbsValue (words : List U64) :
    words.foldr (fun word higher => word.val + 2 ^ 64 * higher) 0 =
      DivisionSpecIndependent.limbsValue words := by
  induction words with
  | nil => rfl
  | cons word words ih => simp only [List.foldr_cons, DivisionSpecIndependent.limbsValue, ih]

theorem decimalValue_eq_mul (c e : ℤ) :
    DivisionSpec.decimalValue c e = (c : ℚ) * (10 : ℚ) ^ e := by
  by_cases hc : c = 0 <;> simp [DivisionSpec.decimalValue, hc]

theorem exactValue_eq_value (d : DivisionSpec.FixedExactDecimal) :
    DivisionSpec.exactValue d = DivisionSpecIndependent.value d := by
  unfold DivisionSpec.exactValue DivisionSpecIndependent.value
  rw [decimalValue_eq_mul]
  simp only [DivisionSpec.coefficientValue, DivisionSpecIndependent.coefficientValue, foldr_eq_limbsValue]
  cases d.negative <;> simp

theorem fitsStorage_iff_storable (q : ℚ) :
    DivisionSpec.FitsStorage q ↔ DivisionSpecIndependent.Storable q := by
  rw [DivisionSpecIndependent.storable_iff]
  constructor
  · rintro ⟨c, e, hc, he, hq⟩
    refine ⟨c.natAbs, hc, e, he, ?_⟩
    rw [← hq, decimalValue_eq_mul, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 10 ^ e)]
    simp [Nat.cast_natAbs]
  · rintro ⟨c, hc, e, he, hq⟩
    rcases lt_or_ge q 0 with hneg | hnonneg
    · refine ⟨-(c : ℤ), e, by simpa using hc, he, ?_⟩
      rw [decimalValue_eq_mul, Int.cast_neg, Int.cast_natCast, neg_mul, ← hq, abs_of_neg hneg,
        neg_neg]
    · exact ⟨c, e, hc, he, by rw [decimalValue_eq_mul, Int.cast_natCast, ← hq,
        abs_of_nonneg hnonneg]⟩

theorem dvd_ten_pow_log2 {d k : ℕ} (hd : d ≠ 0) (h : d ∣ 10 ^ k) :
    d ∣ 10 ^ d.log2 := by
  apply (Nat.factorization_prime_le_iff_dvd hd (by positivity)).1
  intro p hp
  have hbound : d.factorization p ≤ d.log2 :=
    (Nat.le_log2 hd).2 <|
      (Nat.pow_le_pow_left hp.two_le _).trans (Nat.ordProj_le p hd)
  by_cases hzero : (10 : ℕ).factorization p = 0
  · have hle := (Nat.factorization_le_iff_dvd hd (by positivity)).2 h p
    simpa [Nat.factorization_pow, hzero] using hle
  · have hpos : 1 ≤ (10 : ℕ).factorization p := Nat.pos_of_ne_zero hzero
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact hbound.trans (Nat.le_mul_of_pos_right _ hpos)

theorem den_dvd_of_nat_div (m n : ℕ) :
    (((m : ℚ) / (n : ℚ)).den) ∣ n := by
  have h := Rat.den_dvd (m : ℤ) (n : ℤ)
  simp only [Rat.divInt_eq_div, Int.cast_natCast, Int.natCast_dvd_natCast] at h
  exact h

theorem finiteDecimal_iff_isFiniteDecimal (q : ℚ) :
    DivisionSpec.FiniteDecimal q ↔ DivisionSpecIndependent.IsFiniteDecimal q := by
  constructor
  · rintro ⟨m, hm⟩
    have hmul : (10 : ℚ) ^ q.den.log2 = (q.den : ℚ) * (m : ℚ) := by exact_mod_cast hm
    have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have hm_ne : (m : ℚ) ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hmul
      exact (by positivity : (0 : ℚ) < 10 ^ q.den.log2).ne' hmul
    refine ⟨q.num.natAbs * m, -(q.den.log2 : ℤ), ?_⟩
    rw [Rat.abs_def, Rat.divInt_eq_div, zpow_neg, zpow_natCast, hmul]
    push_cast
    field_simp
    simp [Nat.cast_natAbs]
  · rintro ⟨c, e, h⟩
    have denEq : |q|.den = q.den := Rat.den_abs_eq_den q
    cases e with
    | ofNat k =>
      have hnat : |q| = ((c * 10 ^ k : ℕ) : ℚ) := by
        simpa [zpow_natCast, Nat.cast_mul, Nat.cast_pow] using h
      rw [hnat] at denEq
      have hOne : q.den = 1 := denEq.symm.trans (Rat.den_natCast _)
      simp [DivisionSpec.FiniteDecimal, hOne]
    | negSucc k =>
      have hdiv : |q| = (c : ℚ) / ((10 ^ (k + 1) : ℕ) : ℚ) := by
        simpa [zpow_negSucc, div_eq_mul_inv, Nat.cast_pow] using h
      have hdvd := den_dvd_of_nat_div c (10 ^ (k + 1))
      rw [← hdiv, denEq] at hdvd
      exact dvd_ten_pow_log2 q.den_ne_zero hdvd

theorem roundHalfEven_nearest (q : ℚ) :
    DivisionSpecIndependent.HalfEvenNearest q (DivisionSpec.roundHalfEven q) := by
  let lower : ℤ := ⌊q⌋
  let fraction : ℚ := q - (lower : ℚ)
  have h0 : 0 ≤ fraction := Int.fract_nonneg q
  have h1 : fraction < 1 := Int.fract_lt_one q
  have hparity : Even lower ↔ lower % 2 = 0 := even_iff_two_dvd.trans Int.dvd_iff_emod_eq_zero
  change DivisionSpecIndependent.HalfEvenNearest q
    (if fraction < 1 / 2 ∨ (fraction = 1 / 2 ∧ lower % 2 = 0) then lower else lower + 1)
  split
  · rename_i h
    change |fraction| < 1 / 2 ∨ (|fraction| = 1 / 2 ∧ Even lower)
    rw [abs_of_nonneg h0, hparity]
    exact h
  · rename_i h
    have hge : 1 / 2 ≤ fraction := le_of_not_gt fun hlt => h (Or.inl hlt)
    have hdist : |q - ((lower + 1 : ℤ) : ℚ)| = 1 - fraction := by
      rw [show q - ((lower + 1 : ℤ) : ℚ) = fraction - 1 by dsimp [fraction]; push_cast; ring,
        abs_of_neg (sub_neg.mpr h1), neg_sub]
    unfold DivisionSpecIndependent.HalfEvenNearest
    rw [hdist]
    rcases eq_or_lt_of_le hge with heq | hlt
    · refine Or.inr ⟨by linarith, Int.even_add_one.mpr ?_⟩
      intro heven
      exact h (Or.inr ⟨heq.symm, hparity.mp heven⟩)
    · exact Or.inl (by linarith)

theorem halfEvenNearest_iff (q : ℚ) (n : ℤ) :
    DivisionSpecIndependent.HalfEvenNearest q n ↔ n = DivisionSpec.roundHalfEven q :=
  ⟨fun h => DivisionSpecIndependent.halfEven_unique q n _ h (roundHalfEven_nearest q),
    fun h => h.symm ▸ roundHalfEven_nearest q⟩

theorem requiredValue_iff (k : DivisionSpecIndependent.Kind) (q r : ℚ) :
    DivisionSpecIndependent.RequiredValue k q r ↔
      DivisionSpec.HasRequiredFiniteQuotient k q ∧ r = DivisionSpec.requiredValue k q := by
  cases k with
  | Exact =>
    simp only [DivisionSpecIndependent.RequiredValue, DivisionSpec.HasRequiredFiniteQuotient,
      DivisionSpec.requiredValue, finiteDecimal_iff_isFiniteDecimal]
  | Floor => exact ⟨fun h => ⟨trivial, h⟩, And.right⟩
  | Ceil =>
    have hceil : ⌈q⌉ = q.ceil := by
      rw [Rat.ceil_eq_neg_floor_neg]
      change -⌊-q⌋ = -(-q).floor
      rfl
    simp only [DivisionSpecIndependent.RequiredValue, DivisionSpec.HasRequiredFiniteQuotient, true_and,
      DivisionSpec.requiredValue, hceil]
  | HalfEven s =>
    simp only [DivisionSpecIndependent.RequiredValue, halfEvenNearest_iff,
      DivisionSpec.HasRequiredFiniteQuotient, true_and, DivisionSpec.requiredValue, zpow_neg, zpow_natCast,
      exists_eq_left, div_eq_mul_inv, inv_inv]

end Feelite.DivisionEquiv
