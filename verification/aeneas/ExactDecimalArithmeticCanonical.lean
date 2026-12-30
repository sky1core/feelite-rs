import ExactDecimalArithmeticSpec
import Mathlib.Order.Int.LeastGreatest

namespace Feelite.ExactDecimalArithmeticCanonical

open Aeneas.Std
open Feelite.ExactDecimalArithmeticSpec
open feelite_decnum (Uint256)
open feelite_decnum.fixed_exact.normalized (FixedExactDecimal)

structure Canonical (stored : FixedExactDecimal) : Prop where
  zero : coefficientValue stored.coefficient = 0 → stored.exponent.val = 0 ∧ stored.negative = false
  reduced : coefficientValue stored.coefficient ≠ 0 → stored.exponent.val ≠ 2 ^ 63 - 1 →
    ¬ (10 : Nat) ∣ coefficientValue stored.coefficient

namespace Words

def radix : Nat := 2 ^ 64

theorem radix_pos : 0 < radix := by decide

def wordsValue (words : List U64) : Nat :=
  words.foldr (fun word higher => word.val + radix * higher) 0

private theorem value_cons (word : U64) (words : List U64) :
    wordsValue (word :: words) = word.val + radix * wordsValue words := rfl

def encodeWords : Nat → Nat → List U64
  | 0, _ => []
  | length + 1, n =>
    U64.ofNatCore (n % radix) (Nat.mod_lt _ radix_pos) :: encodeWords length (n / radix)

theorem encodeWords_length (length n : Nat) : (encodeWords length n).length = length := by
  induction length generalizing n with
  | zero => rfl
  | succ length ih => simp [encodeWords, ih]

theorem wordsValue_encode (length n : Nat) (bound : n < radix ^ length) :
    wordsValue (encodeWords length n) = n := by
  induction length generalizing n with
  | zero =>
    simp at bound
    change 0 = n
    omega
  | succ length ih =>
    have quotientBound : n / radix < radix ^ length :=
      (Nat.div_lt_iff_lt_mul radix_pos).2 (by simpa [pow_succ] using bound)
    change n % radix + radix * wordsValue (encodeWords length (n / radix)) = n
    rw [ih _ quotientBound, Nat.mod_add_div]

theorem wordsValue_lt (words : List U64) : wordsValue words < radix ^ words.length := by
  induction words with
  | nil => decide
  | cons word words ih =>
    rw [value_cons, List.length_cons, pow_succ, Nat.mul_comm (radix ^ words.length)]
    have wordBound : word.val < radix := U64.lt_succ_max word
    calc
      _ < radix + radix * wordsValue words := Nat.add_lt_add_right wordBound _
      _ = radix * (wordsValue words + 1) := by rw [Nat.mul_succ, Nat.add_comm radix]
      _ ≤ _ := Nat.mul_le_mul_left radix ih

private theorem value_injective {left right : List U64}
    (lengths : left.length = right.length) (values : wordsValue left = wordsValue right) : left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp_all
  | cons a left ih =>
    cases right with
    | nil => simp at lengths
    | cons b right =>
      have ha : a.val < radix := U64.lt_succ_max a
      have hb : b.val < radix := U64.lt_succ_max b
      have low := congrArg (fun n => n % radix) values
      simp only [value_cons, Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.zero_mul,
        Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at low
      have same : a = b := (UScalar.eq_equiv a b).2 low
      subst b
      simp only [value_cons] at values
      have tail := Nat.eq_of_mul_eq_mul_left radix_pos (Nat.add_left_cancel values)
      exact congrArg (List.cons a) (ih (by simpa using lengths) tail)

private def encode256 (n : Nat) : Uint256 :=
  Array.make 4#usize (encodeWords 4 n) (encodeWords_length 4 n)

private theorem coefficientValue_encode256 {n : Nat} (fits : n < 2 ^ 256) :
    coefficientValue (encode256 n) = n := wordsValue_encode 4 n fits

private theorem coefficientValue_lt (coefficient : Uint256) :
    coefficientValue coefficient < 2 ^ 256 := by
  have bound := wordsValue_lt coefficient.val
  rw [coefficient.property] at bound
  exact bound

theorem coefficientValue_injective {left right : Uint256}
    (values : coefficientValue left = coefficientValue right) : left = right := by
  apply Aeneas.Std.Array.ext
  exact value_injective (left.property.trans right.property.symm) values

end Words

private def signedCoefficient (stored : FixedExactDecimal) : Int :=
  if stored.negative then -(coefficientValue stored.coefficient : Int)
  else coefficientValue stored.coefficient

private theorem signedCoefficient_natAbs (stored : FixedExactDecimal) :
    (signedCoefficient stored).natAbs = coefficientValue stored.coefficient := by
  unfold signedCoefficient
  split <;> simp

private theorem negative_iff {stored : FixedExactDecimal} (canonical : Canonical stored) :
    stored.negative = true ↔ signedCoefficient stored < 0 := by
  cases h : stored.negative with
  | false => simp [signedCoefficient, h]
  | true =>
    have nonzero : coefficientValue stored.coefficient ≠ 0 :=
      fun zero => Bool.noConfusion (h.symm.trans (canonical.zero zero).2)
    simp [signedCoefficient, h, Nat.pos_of_ne_zero nonzero]

private theorem ten_ne_zero : (10 : ℚ) ≠ 0 := by decide

private theorem exactValue_zero_iff (stored : FixedExactDecimal) :
    exactValue stored = 0 ↔ coefficientValue stored.coefficient = 0 := by
  change (signedCoefficient stored : ℚ) * (10 : ℚ) ^ stored.exponent.val = 0 ↔ _
  rw [← signedCoefficient_natAbs stored, mul_eq_zero]
  simp [zpow_ne_zero _ ten_ne_zero]

private theorem signed_natAbs (c : Int) :
    (if c < 0 then -(c.natAbs : Int) else (c.natAbs : Int)) = c := by
  split
  · have h := Int.natAbs_of_nonneg (a := -c) (by omega)
    rw [Int.natAbs_neg] at h
    omega
  · exact Int.natAbs_of_nonneg (by omega)

theorem stored_fits (x : FixedExactDecimal) : FitsStorage (exactValue x) := by
  refine ⟨signedCoefficient x, x.exponent.val, ?_, x.exponent.hBounds.1,
    x.exponent.hBounds.2, rfl⟩
  rw [signedCoefficient_natAbs]
  exact Words.coefficientValue_lt x.coefficient

theorem canonical_exists {q : ℚ} (fits : FitsStorage q) :
    ∃ stored : FixedExactDecimal, exactValue stored = q ∧ Canonical stored := by
  by_cases hq : q = 0
  · let stored : FixedExactDecimal := ⟨Words.encode256 0, 0#i64, false⟩
    have magnitude : coefficientValue stored.coefficient = 0 :=
      Words.coefficientValue_encode256 (by decide)
    refine ⟨stored, ((exactValue_zero_iff stored).2 magnitude).trans hq.symm, ?_⟩
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun nonzero => False.elim (nonzero magnitude)⟩
  let P (e : Int) :=
    -(2 ^ 63 : Int) ≤ e ∧ e < 2 ^ 63 ∧ ∃ c : Int, c.natAbs < 2 ^ 256 ∧ decimalValue c e = q
  have bounded : ∃ b : Int, ∀ e : Int, P e → e ≤ b := by
    refine ⟨2 ^ 63 - 1, fun e he => ?_⟩
    have upper := he.2.1
    omega
  have nonempty : ∃ e : Int, P e := by
    obtain ⟨c, e, hc, hlo, hhi, heq⟩ := fits
    exact ⟨e, hlo, hhi, c, hc, heq⟩
  obtain ⟨e, ⟨hlo, hhi, c, hc, heq⟩, greatest⟩ :=
    Int.exists_greatest_of_bdd bounded nonempty
  let exponent := I64.ofIntCore e ⟨hlo, hhi⟩
  let stored : FixedExactDecimal := ⟨Words.encode256 c.natAbs, exponent, decide (c < 0)⟩
  have magnitude : coefficientValue stored.coefficient = c.natAbs :=
    Words.coefficientValue_encode256 hc
  have exponentValue : stored.exponent.val = e := I64.ofInt_val_eq ⟨hlo, hhi⟩
  have value : exactValue stored = q := by
    change decimalValue (signedCoefficient stored) stored.exponent.val = q
    rw [exponentValue, ← heq]
    congr 1
    unfold signedCoefficient
    rw [magnitude]
    simpa only [show stored.negative = decide (c < 0) from rfl, decide_eq_true_eq]
      using signed_natAbs c
  refine ⟨stored, value, ⟨?_, ?_⟩⟩
  · intro zero
    exact False.elim (hq (value.symm.trans ((exactValue_zero_iff stored).2 zero)))
  rw [magnitude, exponentValue]
  intro _ unsaturated divisible
  have divides : (10 : Int) ∣ c := Int.natAbs_dvd_natAbs.mp divisible
  obtain ⟨d, hd⟩ := divides
  have quotientBound : d.natAbs < 2 ^ 256 := by
    rw [hd, Int.natAbs_mul] at hc
    change 10 * d.natAbs < 2 ^ 256 at hc
    omega
  have quotientValue : decimalValue d (e + 1) = q := by
    rw [← heq, hd]
    simp only [decimalValue, Int.cast_mul, zpow_add₀ ten_ne_zero, zpow_one]
    change (d : ℚ) * ((10 : ℚ) ^ e * 10) = (10 * (d : ℚ)) * (10 : ℚ) ^ e
    ac_rfl
  have next : P (e + 1) := ⟨by omega, by omega, d, quotientBound, quotientValue⟩
  exact (Int.not_le.mpr (by omega : e < e + 1)) (greatest _ next)

private theorem coefficient_dvd_of_exponent_lt {c d e f : Int} (hlt : e < f)
    (same : decimalValue c e = decimalValue d f) : (10 : Int) ∣ c := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ f - e - 1 by omega)
  have shift : f = e + (↑(n + 1) : Int) := by omega
  have factor : (c : ℚ) = (d : ℚ) * (10 : ℚ) ^ (n + 1) := by
    apply mul_right_cancel₀ (zpow_ne_zero e ten_ne_zero)
    calc
      _ = decimalValue d f := same
      _ = _ := by
        rw [decimalValue, shift, zpow_add₀ ten_ne_zero, zpow_natCast]
        ac_rfl
  have coefficient : c = d * 10 ^ (n + 1) := by exact_mod_cast factor
  exact ⟨d * 10 ^ n, by rw [coefficient, pow_succ]; ac_rfl⟩

private theorem exponent_not_lt {left right : FixedExactDecimal} (hl : Canonical left)
    (nonzero : coefficientValue left.coefficient ≠ 0) (same : exactValue left = exactValue right) :
    ¬ left.exponent.val < right.exponent.val := by
  intro hlt
  have hhi : right.exponent.val < (2 ^ 63 : Int) := right.exponent.hBounds.2
  have divides := coefficient_dvd_of_exponent_lt hlt
    (show decimalValue (signedCoefficient left) left.exponent.val =
      decimalValue (signedCoefficient right) right.exponent.val from same)
  apply hl.reduced nonzero (by omega)
  rw [← signedCoefficient_natAbs left]
  exact Int.natAbs_dvd_natAbs.mpr divides

theorem canonical_unique {left right : FixedExactDecimal}
    (hl : Canonical left) (hr : Canonical right) (same : exactValue left = exactValue right) :
    left = right := by
  have exponentValue : left.exponent.val = right.exponent.val := by
    by_cases hzero : exactValue left = 0
    · exact ((hl.zero ((exactValue_zero_iff left).1 hzero)).1).trans
        ((hr.zero ((exactValue_zero_iff right).1 (same.symm.trans hzero))).1).symm
    · have nonzeroL := mt (exactValue_zero_iff left).2 hzero
      have nonzeroR := mt (exactValue_zero_iff right).2 (fun h => hzero (same.trans h))
      exact le_antisymm (le_of_not_gt (exponent_not_lt hr nonzeroR same.symm))
        (le_of_not_gt (exponent_not_lt hl nonzeroL same))
  change decimalValue (signedCoefficient left) left.exponent.val =
    decimalValue (signedCoefficient right) right.exponent.val at same
  rw [exponentValue, decimalValue, decimalValue] at same
  have signed : signedCoefficient left = signedCoefficient right := by
    exact_mod_cast mul_right_cancel₀ (zpow_ne_zero right.exponent.val ten_ne_zero) same
  have magnitudes := congrArg Int.natAbs signed
  simp only [signedCoefficient_natAbs] at magnitudes
  have signs : left.negative = right.negative := by
    apply Bool.eq_iff_iff.mpr
    rw [negative_iff hl, negative_iff hr, signed]
  have coefficients := Words.coefficientValue_injective magnitudes
  have exponents := (IScalar.eq_equiv left.exponent right.exponent).2 exponentValue
  cases left
  cases right
  simp_all

#print axioms canonical_exists
#print axioms canonical_unique
#print axioms stored_fits

end Feelite.ExactDecimalArithmeticCanonical
