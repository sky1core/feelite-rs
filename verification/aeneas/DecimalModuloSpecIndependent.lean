import DecimalModuloSpec
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Independent specification of the required result of `fixed_modulo.decimal_modulo`
(the exact remainder of FEEL `modulo`).

The exact floor remainder is `a − b × floor(a / b)`, with the divisor's sign when
nonzero. Division by zero reports `DIVISION_BY_ZERO`; an unrepresentable final result
reports `NUMBER_OVERFLOW`. Only the final result's range matters, not the sizes of
temporary quotients, products or aligned coefficients. The evaluator separately checks
the stored range of 76 normalized significant, integer-part and fractional digits.
Equivalent stored representations give the same success or failure and result.
* DMN 1.6 Table 77, row `modulo(dividend, divisor)` and its eight examples.
-/

open Aeneas Aeneas.Std feelite_decnum

namespace Feelite.DecimalModuloSpecIndependent

open DecimalModuloSpec (resultView)

abbrev Decimal := fixed_exact.normalized.FixedExactDecimal
abbrev ModuloError := fixed_modulo.FixedModuloError
abbrev ModuloResult := core.result.Result Decimal ModuloError

/-! ## Value of a `FixedExactDecimal` -/

/-- Little-endian base-2^64 value of a word list (Verus `prefix`/`weight`). -/
def limbsValue : List Std.U64 → Nat
  | [] => 0
  | w :: ws => w.val + 2 ^ 64 * limbsValue ws

/-- The coefficient as a natural number (Verus `magnitude`). -/
def coefficientValue (d : Decimal) : Nat := limbsValue d.coefficient.val

theorem coefficientValue_eq_magnitude (d : Decimal) (w0 w1 w2 w3 : Std.U64)
    (h : d.coefficient.val = [w0, w1, w2, w3]) :
    coefficientValue d =
      w0.val + w1.val * 18446744073709551616 + w2.val * 340282366920938463463374607431768211456
        + w3.val * 6277101735386680763835789423207666416102355444464034512896 := by
  simp only [coefficientValue, limbsValue, h]
  ring

/-- value = (-1)^negative × coefficient × 10^exponent. -/
def value (d : Decimal) : ℚ :=
  (if d.negative then -1 else 1) * (coefficientValue d : ℚ) * (10 : ℚ) ^ d.exponent.val

/-! ## Finite decimals and the 256-bit kernel coefficient limit

The trailing-zero-free coefficient is the least `c` over representations
`|q| = c·10^e`, so a coefficient fits in 256 bits exactly when some representation
has `c < 2^256`. The kernel coefficient predicate is not the evaluator digit limit. -/

def coefficientBound : ℕ := 2 ^ 256

/-- `q` is a finite decimal. -/
def IsFiniteDecimal (q : ℚ) : Prop := ∃ c : ℕ, ∃ e : ℤ, |q| = c * 10 ^ e

/-- The trailing-zero-free coefficient of the finite decimal `q` is below 2^256. -/
def Fits256 (q : ℚ) : Prop := ∃ c : ℕ, c < coefficientBound ∧ ∃ e : ℤ, |q| = c * 10 ^ e

/-! ## The required remainder (DMN Table 77)

`modulo(dividend, divisor) = dividend − divisor × floor(dividend / divisor)`, exact, no
rounding of the quotient or of the remainder. Defined for `divisor ≠ 0`. -/

def remainder (a b : ℚ) : ℚ := a - b * ⌊a / b⌋

/-- A zero divisor reports division by zero. Otherwise only the exact remainder's
coefficient determines whether success or overflow is required. -/
def Allowed (a b : Decimal) : ModuloResult → Prop
  | .Ok d => value b ≠ 0 ∧ Fits256 (remainder (value a) (value b)) ∧
      value d = remainder (value a) (value b)
  | .Err .DivisionByZero => value b = 0
  | .Err .CoefficientOverflow => value b ≠ 0 ∧ ¬ Fits256 (remainder (value a) (value b))

/-- The kernel must return an allowed result in the outer Aeneas Result for all
field values of both inputs. -/
def TargetFor (f : Decimal → Decimal → Result DecimalModuloSpec.RawModuloResult) : Prop :=
  ∀ a b : Decimal, ∃ res, f a b = Result.ok res ∧ Allowed a b (resultView res)

def Target : Prop := TargetFor DecimalModuloSpec.run

/-! ## Facts about stored values -/

theorem limbsValue_lt (l : List Std.U64) : limbsValue l < 2 ^ (64 * l.length) := by
  induction l with
  | nil => simp [limbsValue]
  | cons w ws ih =>
    have hw : w.val < 2 ^ 64 := by
      have := UScalar.hBounds w
      simpa [UScalarTy.numBits] using this
    simp only [limbsValue, List.length_cons]
    rw [show 64 * (ws.length + 1) = 64 + 64 * ws.length by ring, pow_add]
    have : 2 ^ 64 * limbsValue ws + 2 ^ 64 ≤ 2 ^ 64 * 2 ^ (64 * ws.length) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ih
    omega

theorem coefficientValue_lt (d : Decimal) : coefficientValue d < coefficientBound := by
  have h := limbsValue_lt d.coefficient.val
  have hl : d.coefficient.val.length = 4 := by
    simp
  rw [hl] at h
  simpa [coefficientValue, coefficientBound] using h

theorem abs_value (d : Decimal) :
    |value d| = (coefficientValue d : ℚ) * 10 ^ d.exponent.val := by
  unfold value
  have h : (0 : ℚ) ≤ (coefficientValue d : ℚ) * 10 ^ d.exponent.val := by positivity
  split
  · rw [show (-1 : ℚ) * coefficientValue d * 10 ^ d.exponent.val =
      -((coefficientValue d : ℚ) * 10 ^ d.exponent.val) by ring, abs_neg, abs_of_nonneg h]
  · rw [show (1 : ℚ) * coefficientValue d * 10 ^ d.exponent.val =
      (coefficientValue d : ℚ) * 10 ^ d.exponent.val by ring, abs_of_nonneg h]

theorem fits_value (d : Decimal) : Fits256 (value d) :=
  ⟨coefficientValue d, coefficientValue_lt d, d.exponent.val, abs_value d⟩

theorem value_eq_zero_iff (d : Decimal) : value d = 0 ↔ coefficientValue d = 0 := by
  rw [← abs_eq_zero, abs_value]
  have : (10 : ℚ) ^ d.exponent.val ≠ 0 := by positivity
  simp [this]

/-! ## Consistency of DMN's two sentences: the formula gives the divisor's sign -/

theorem remainder_sign_pos (a b : ℚ) (hb : 0 < b) :
    0 ≤ remainder a b ∧ remainder a b < b := by
  unfold remainder
  have h1 := Int.floor_le (a / b)
  have h2 := Int.lt_floor_add_one (a / b)
  have hb0 : b ≠ 0 := by intro h; rw [h] at hb; exact lt_irrefl _ hb
  have e : a = b * (a / b) := by field_simp
  constructor <;> nlinarith

theorem remainder_sign_neg (a b : ℚ) (hb : b < 0) :
    b < remainder a b ∧ remainder a b ≤ 0 := by
  unfold remainder
  have h1 := Int.floor_le (a / b)
  have h2 := Int.lt_floor_add_one (a / b)
  have hb0 : b ≠ 0 := by intro h; rw [h] at hb; exact lt_irrefl _ hb
  have e : a = b * (a / b) := by field_simp
  constructor <;> nlinarith

theorem abs_remainder_lt (a b : ℚ) (hb : b ≠ 0) : |remainder a b| < |b| := by
  rcases lt_or_gt_of_ne hb with h | h
  · obtain ⟨h1, h2⟩ := remainder_sign_neg a b h
    rw [abs_of_nonpos h2, abs_of_neg h]; linarith
  · obtain ⟨h1, h2⟩ := remainder_sign_pos a b h
    rw [abs_of_nonneg h1, abs_of_pos h]; linarith

/-- The remainder is congruent to the dividend modulo the divisor. -/
theorem sub_remainder (a b : ℚ) : a - remainder a b = b * ⌊a / b⌋ := by
  unfold remainder; ring

/-! ## Result cases -/

theorem allowed_zero_divisor (a b : Decimal) (hb : value b = 0) (res : ModuloResult) :
    Allowed a b res ↔ res = .Err .DivisionByZero := by
  constructor
  · intro h
    rcases res with d | e
    · exact absurd hb h.1
    · cases e
      · rfl
      · exact absurd hb h.1
  · rintro rfl; exact hb

theorem allowed_final_overflow (a b : Decimal) (hb : value b ≠ 0)
    (hr : ¬ Fits256 (remainder (value a) (value b))) (res : ModuloResult) :
    Allowed a b res ↔ res = .Err .CoefficientOverflow := by
  constructor
  · intro h
    rcases res with d | e
    · exact absurd h.2.1 hr
    · cases e
      · exact absurd h hb
      · rfl
  · rintro rfl; exact ⟨hb, hr⟩

theorem allowed_ok_required (a b : Decimal) (hb : value b ≠ 0)
    (hr : Fits256 (remainder (value a) (value b))) (res : ModuloResult) :
    Allowed a b res ↔ ∃ d, res = .Ok d ∧ value d = remainder (value a) (value b) := by
  constructor
  · intro h
    rcases res with d | e
    · exact ⟨d, rfl, h.2.2⟩
    · cases e
      · exact absurd h hb
      · exact absurd hr h.2
  · rintro ⟨d, rfl, hd⟩
    exact ⟨hb, hr, hd⟩

/-! ## Satisfiability: every input has an allowed result

Whenever the exact remainder fits in 256 bits, it can be stored with an `i64` exponent:
the remainder is a multiple of `10^min(ea, eb)` and `|r| < |b|`, so an exponent in
`[min(ea, eb), eb]` always works. -/

theorem zpow_toNat (j : ℤ) (hj : 0 ≤ j) : (10 : ℚ) ^ j = ((10 ^ j.toNat : ℕ) : ℚ) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
  simp

theorem pow_toNat (j : ℤ) (hj : 0 ≤ j) : (10 : ℚ) ^ j.toNat = 10 ^ j := by
  rw [← zpow_natCast, Int.toNat_of_nonneg hj]

/-- Test-input and witness constructor: coefficient `c` split into four little-endian words. -/
def mkDec (c : Nat) (e : Std.I64) (neg : Bool) : Decimal where
  coefficient :=
    Array.from
      [⟨BitVec.ofNat 64 c⟩, ⟨BitVec.ofNat 64 (c / 2 ^ 64)⟩,
       ⟨BitVec.ofNat 64 (c / 2 ^ 128)⟩, ⟨BitVec.ofNat 64 (c / 2 ^ 192)⟩]
      (by rfl)
  exponent := e
  negative := neg

theorem coefficientValue_mkDec (c : Nat) (e : Std.I64) (neg : Bool) (hc : c < 2 ^ 256) :
    coefficientValue (mkDec c e neg) = c := by
  simp only [coefficientValue, mkDec, Array.from_val, limbsValue, UScalar.val,
    BitVec.toNat_ofNat, UScalarTy.numBits, Nat.reducePow]
  omega

theorem value_mkDec (c : Nat) (e : Std.I64) (neg : Bool) (hc : c < 2 ^ 256) :
    value (mkDec c e neg) = (if neg then -1 else 1) * (c : ℚ) * 10 ^ e.val := by
  simp only [value, coefficientValue_mkDec c e neg hc]
  rfl

theorem i64_bounds (x : Std.I64) : -2 ^ 63 ≤ x.val ∧ x.val < 2 ^ 63 := by
  have h := IScalar.hBounds x
  simpa [IScalarTy.numBits] using h

/-- The remainder is a multiple of `10^min(ea, eb)`. -/
theorem remainder_mul_pow (a b : Decimal) :
    ∃ k : ℤ, remainder (value a) (value b) =
      k * 10 ^ (min a.exponent.val b.exponent.val) := by
  set m := min a.exponent.val b.exponent.val
  have ha : ∃ k : ℤ, value a = k * 10 ^ m := by
    refine ⟨(if a.negative then -1 else 1) * coefficientValue a *
      (10 ^ (a.exponent.val - m).toNat : ℕ), ?_⟩
    have hm : (10 : ℚ) ^ a.exponent.val = 10 ^ (a.exponent.val - m) * 10 ^ m := by
      rw [← zpow_add₀ (by norm_num)]; ring_nf
    rw [value, hm, zpow_toNat _ (by omega)]
    split <;> push_cast <;> ring
  have hb : ∃ k : ℤ, value b = k * 10 ^ m := by
    refine ⟨(if b.negative then -1 else 1) * coefficientValue b *
      (10 ^ (b.exponent.val - m).toNat : ℕ), ?_⟩
    have hm : (10 : ℚ) ^ b.exponent.val = 10 ^ (b.exponent.val - m) * 10 ^ m := by
      rw [← zpow_add₀ (by norm_num)]; ring_nf
    rw [value, hm, zpow_toNat _ (by omega)]
    split <;> push_cast <;> ring
  obtain ⟨ka, hka⟩ := ha
  obtain ⟨kb, hkb⟩ := hb
  refine ⟨ka - kb * ⌊value a / value b⌋, ?_⟩
  rw [remainder, hka, hkb]
  push_cast
  ring

theorem exists_stored_value (a b : Decimal) (hb : value b ≠ 0)
    (hr : Fits256 (remainder (value a) (value b))) :
    ∃ d : Decimal, value d = remainder (value a) (value b) := by
  set r := remainder (value a) (value b) with hr_def
  obtain ⟨c, hc, e, he⟩ := hr
  set ea := a.exponent.val
  set eb := b.exponent.val
  set m := min ea eb
  set e' : ℤ := max (min e eb) m
  have hme' : m ≤ e' := le_max_right _ _
  have he'b : e' ≤ eb := max_le (min_le_right _ _) (min_le_right _ _)
  have hea := i64_bounds a.exponent
  have heb := i64_bounds b.exponent
  have hpos : ∀ j : ℤ, (0 : ℚ) < 10 ^ j := fun j => by positivity
  -- |r| / 10^e' is a natural number
  have hint : ∃ c' : ℕ, |r| = c' * 10 ^ e' := by
    by_cases hle : e' ≤ e
    · refine ⟨c * 10 ^ (e - e').toNat, ?_⟩
      rw [he]; push_cast
      rw [pow_toNat (e - e') (by omega), mul_assoc, ← zpow_add₀ (by norm_num)]
      ring_nf
    · have he'm : e' = m := by
        simp only [e'] at hle ⊢; omega
      obtain ⟨k, hk⟩ := remainder_mul_pow a b
      refine ⟨k.natAbs, ?_⟩
      rw [← hr_def] at hk
      rw [hk, he'm, abs_mul, abs_of_pos (hpos _)]
      congr 1
      rw [Nat.cast_natAbs, Int.cast_abs]
  obtain ⟨c', hc'⟩ := hint
  -- c' < 2^256
  have hc'lt : c' < coefficientBound := by
    by_cases hle : e ≤ e'
    · -- c' = c · 10^(e - e') ≤ c
      have h1 : (c' : ℚ) * 10 ^ e' = c * 10 ^ (e - e') * 10 ^ e' := by
        rw [← hc', he, mul_assoc, ← zpow_add₀ (by norm_num)]; ring_nf
      have h2 : (c' : ℚ) = c * 10 ^ (e - e') :=
        mul_right_cancel₀ (ne_of_gt (hpos e')) h1
      have h3 : (10 : ℚ) ^ (e - e') ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      have h4 : (c' : ℚ) ≤ c := by
        rw [h2]; exact mul_le_of_le_one_right (by positivity) h3
      have h5 : (c' : ℚ) < coefficientBound := lt_of_le_of_lt h4 (by exact_mod_cast hc)
      exact_mod_cast h5
    · -- e' < e forces e' = eb, and |r| < |b| = cb · 10^eb
      have he'eb : e' = eb := by simp only [e'] at hle ⊢; omega
      have hlt := abs_remainder_lt (value a) (value b) hb
      rw [← hr_def, hc', abs_value, he'eb] at hlt
      have h6 : (c' : ℚ) < coefficientValue b := lt_of_mul_lt_mul_right hlt (le_of_lt (hpos _))
      have h7 : c' < coefficientValue b := by exact_mod_cast h6
      exact lt_trans h7 (coefficientValue_lt b)
  have hb' : -2 ^ (IScalarTy.I64.numBits - 1) ≤ e' ∧ e' < 2 ^ (IScalarTy.I64.numBits - 1) := by
    simp only [IScalarTy.numBits]; omega
  refine ⟨mkDec c' (IScalar.ofIntCore e' hb') (decide (r < 0)), ?_⟩
  rw [value_mkDec _ _ _ hc'lt, IScalar.ofInt_val_eq]
  by_cases hneg : r < 0
  · simp only [hneg, decide_true, ↓reduceIte]
    rw [abs_of_neg hneg] at hc'
    linarith
  · simp only [hneg, decide_false]
    rw [abs_of_nonneg (not_lt.1 hneg)] at hc'
    simp [hc']

theorem allowed_nonempty (a b : Decimal) : ∃ res, Allowed a b res := by
  by_cases hb : value b = 0
  · exact ⟨.Err .DivisionByZero, hb⟩
  · by_cases hr : Fits256 (remainder (value a) (value b))
    · obtain ⟨d, hd⟩ := exists_stored_value a b hb hr
      exact ⟨.Ok d, hb, hr, hd⟩
    · exact ⟨.Err .CoefficientOverflow, hb, hr⟩

/-! ## Tools for the checks -/

def IsIntQ (x : ℚ) : Prop := x.den = 1

instance : DecidablePred IsIntQ := fun x => inferInstanceAs (Decidable (x.den = 1))

theorem fits_of (q : ℚ) (c : ℕ) (e : ℤ)
    (h : decide (c < coefficientBound ∧ |q| = c * 10 ^ e) = true) : Fits256 q := by
  have h' := of_decide_eq_true h
  exact ⟨c, h'.1, e, h'.2⟩

/-- If `|q|` is not a multiple of `10^E`, every representation has exponent `< E`, hence a
coefficient `≥ |q| / 10^(E-1)`. -/
theorem not_fits_of (q : ℚ) (E : ℤ)
    (h : decide (¬ IsIntQ (|q| / 10 ^ E) ∧ (coefficientBound : ℚ) ≤ |q| / 10 ^ (E - 1)) = true) :
    ¬ Fits256 q := by
  obtain ⟨h1, h2⟩ := of_decide_eq_true h
  rintro ⟨c, hc, e, he⟩
  by_cases hE : E ≤ e
  · apply h1
    have : |q| / 10 ^ E = ((c * 10 ^ (e - E).toNat : ℕ) : ℚ) := by
      rw [he]; push_cast
      rw [pow_toNat (e - E) (by omega), mul_div_assoc, zpow_sub₀ (by norm_num)]
    rw [IsIntQ, this, Rat.den_natCast]
  · have h3 : |q| / 10 ^ (E - 1) = c * 10 ^ (e - (E - 1)) := by
      rw [he, mul_div_assoc, ← zpow_sub₀ (by norm_num : (10 : ℚ) ≠ 0)]
    have h4 : (10 : ℚ) ^ (e - (E - 1)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have h5 : (c : ℚ) * 10 ^ (e - (E - 1)) ≤ c := mul_le_of_le_one_right (by positivity) h4
    have h6 : (c : ℚ) < coefficientBound := by exact_mod_cast hc
    linarith

theorem den_dvd_of_mul_nat (x : ℚ) (N : ℕ) (m : ℤ) (h : x * N = m) : x.den ∣ N := by
  have hx := Rat.num_div_den x
  have hd : (x.den : ℚ) ≠ 0 := by positivity
  have h1 : (x.num : ℚ) * N = m * x.den := by
    rw [← Rat.mul_den_eq_num, ← h]; ring
  have h2 : (x.num * N : ℤ) = m * x.den := by exact_mod_cast h1
  have h3 : (x.den : ℤ) ∣ x.num * N := ⟨m, by rw [h2]; ring⟩
  have h4 : x.den ∣ x.num.natAbs * N := by
    have := Int.natAbs_dvd_natAbs.2 h3
    simpa [Int.natAbs_mul] using this
  exact (Nat.Coprime.dvd_of_dvd_mul_left (x.reduced.symm) h4)

/-- A rational whose denominator has a prime factor other than 2 and 5 is not a finite
decimal. -/
theorem not_finiteDecimal_of (q : ℚ) (p : ℕ) (hp : p.Prime) (hp10 : ¬ p ∣ 10)
    (hd : p ∣ q.den) : ¬ IsFiniteDecimal q := by
  rintro ⟨c, e, he⟩
  have hint : |q| * ((10 ^ (-e).toNat : ℕ) : ℚ) = ((c * 10 ^ (e + (-e).toNat).toNat : ℕ) : ℤ) := by
    rw [he]; push_cast
    rw [pow_toNat (e + ((-e).toNat : ℤ)) (by omega), zpow_add₀ (by norm_num), zpow_natCast,
      mul_assoc]
  have h1 := den_dvd_of_mul_nat |q| _ _ hint
  rw [Rat.den_abs_eq_den] at h1
  exact hp10 (hp.dvd_of_dvd_pow (dvd_trans hd h1))

/-! ## Checks -/

def dec (c : Nat) (e : Std.I64) (neg : Bool) : Decimal := mkDec c e neg

-- Test-input encoding.
example : coefficientValue (dec (2 ^ 256 - 1) 0#i64 false) = 2 ^ 256 - 1 := by decide +kernel
example : value (dec 101 (-1)#i64 true) = -101 / 10 := by decide +kernel
example : value (dec 1 (-100)#i64 false) = 1 / 10 ^ 100 := by decide +kernel

-- DMN Table 77 examples: Ok with exactly the stated value is the only allowed result.
section DMN

theorem dmn_12_5 (res : ModuloResult) :
    Allowed (dec 12 0#i64 false) (dec 5 0#i64 false) res ↔ ∃ d, res = .Ok d ∧ value d = 2 := by
  have hv : remainder (value (dec 12 0#i64 false)) (value (dec 5 0#i64 false)) = 2 := by
    decide +kernel
  rw [allowed_ok_required _ _ (by decide +kernel), hv]
  exact fits_of _ 2 0 (by decide +kernel)

theorem dmn_m12_5 (res : ModuloResult) :
    Allowed (dec 12 0#i64 true) (dec 5 0#i64 false) res ↔ ∃ d, res = .Ok d ∧ value d = 3 := by
  have hv : remainder (value (dec 12 0#i64 true)) (value (dec 5 0#i64 false)) = 3 := by
    decide +kernel
  rw [allowed_ok_required _ _ (by decide +kernel), hv]
  exact fits_of _ 3 0 (by decide +kernel)

theorem dmn_12_m5 (res : ModuloResult) :
    Allowed (dec 12 0#i64 false) (dec 5 0#i64 true) res ↔ ∃ d, res = .Ok d ∧ value d = -3 := by
  have hv : remainder (value (dec 12 0#i64 false)) (value (dec 5 0#i64 true)) = -3 := by
    decide +kernel
  rw [allowed_ok_required _ _ (by decide +kernel), hv]
  exact fits_of _ 3 0 (by decide +kernel)

theorem dmn_m12_m5 (res : ModuloResult) :
    Allowed (dec 12 0#i64 true) (dec 5 0#i64 true) res ↔ ∃ d, res = .Ok d ∧ value d = -2 := by
  have hv : remainder (value (dec 12 0#i64 true)) (value (dec 5 0#i64 true)) = -2 := by
    decide +kernel
  rw [allowed_ok_required _ _ (by decide +kernel), hv]
  exact fits_of _ 2 0 (by decide +kernel)

/-- 10.1 / 4.5 = 101/45 = 2.2444… is not a finite decimal (3 divides the denominator). -/
theorem quotient_10_1_4_5 (na nb : Bool) :
    ¬ IsFiniteDecimal (value (dec 101 (-1)#i64 na) / value (dec 45 (-1)#i64 nb)) := by
  apply not_finiteDecimal_of _ 3 Nat.prime_three (by norm_num)
  cases na <;> cases nb <;> decide +kernel

theorem dmn_10_1_4_5 (res : ModuloResult) :
    Allowed (dec 101 (-1)#i64 false) (dec 45 (-1)#i64 false) res ↔
      ∃ d, res = .Ok d ∧ value d = 11 / 10 := by
  have hv : remainder (value (dec 101 (-1)#i64 false)) (value (dec 45 (-1)#i64 false)) =
      11 / 10 := by decide +kernel
  rw [allowed_ok_required _ _ (by decide +kernel), hv]
  exact fits_of _ 11 (-1) (by decide +kernel)

theorem dmn_m10_1_4_5 (res : ModuloResult) :
    Allowed (dec 101 (-1)#i64 true) (dec 45 (-1)#i64 false) res ↔
      ∃ d, res = .Ok d ∧ value d = 34 / 10 := by
  have hv : remainder (value (dec 101 (-1)#i64 true)) (value (dec 45 (-1)#i64 false)) =
      34 / 10 := by decide +kernel
  rw [allowed_ok_required _ _ (by decide +kernel), hv]
  exact fits_of _ 34 (-1) (by decide +kernel)

theorem dmn_10_1_m4_5 (res : ModuloResult) :
    Allowed (dec 101 (-1)#i64 false) (dec 45 (-1)#i64 true) res ↔
      ∃ d, res = .Ok d ∧ value d = -34 / 10 := by
  have hv : remainder (value (dec 101 (-1)#i64 false)) (value (dec 45 (-1)#i64 true)) =
      -34 / 10 := by decide +kernel
  rw [allowed_ok_required _ _ (by decide +kernel), hv]
  exact fits_of _ 34 (-1) (by decide +kernel)

theorem dmn_m10_1_m4_5 (res : ModuloResult) :
    Allowed (dec 101 (-1)#i64 true) (dec 45 (-1)#i64 true) res ↔
      ∃ d, res = .Ok d ∧ value d = -11 / 10 := by
  have hv : remainder (value (dec 101 (-1)#i64 true)) (value (dec 45 (-1)#i64 true)) =
      -11 / 10 := by decide +kernel
  rw [allowed_ok_required _ _ (by decide +kernel), hv]
  exact fits_of _ 11 (-1) (by decide +kernel)

end DMN

section Cases

/-- Zero divisor, any dividend, any divisor exponent and sign flag. -/
theorem zero_divisor (a : Decimal) (e : Std.I64) (neg : Bool) (res : ModuloResult) :
    Allowed a (dec 0 e neg) res ↔ res = .Err .DivisionByZero := by
  apply allowed_zero_divisor
  rw [value_eq_zero_iff, dec, coefficientValue_mkDec _ _ _ (by norm_num)]

/-- Zero dividend (any representation), any nonzero divisor: `Ok` with value 0. -/
theorem zero_dividend (a b : Decimal) (ha : value a = 0) (hb : value b ≠ 0)
    (res : ModuloResult) : Allowed a b res ↔ ∃ d, res = .Ok d ∧ value d = 0 := by
  have hv : remainder (value a) (value b) = 0 := by simp [remainder, ha]
  rw [allowed_ok_required _ _ hb, hv]
  have z : Fits256 0 := ⟨0, by decide, 0, by simp⟩
  rw [hv]; exact z

/-- Equal values (any representations): `Ok` with value 0. -/
theorem equal_values (a b : Decimal) (hab : value a = value b) (hb : value b ≠ 0)
    (res : ModuloResult) : Allowed a b res ↔ ∃ d, res = .Ok d ∧ value d = 0 := by
  have hq : value a / value b = 1 := by rw [hab, div_self hb]
  have hv : remainder (value a) (value b) = 0 := by rw [remainder, hq]; simp [hab]
  rw [allowed_ok_required _ _ hb, hv]
  have z : Fits256 0 := ⟨0, by decide, 0, by simp⟩
  rw [hv]; exact z

example (res : ModuloResult) :
    Allowed (dec 25 (-1)#i64 true) (dec 2500 (-3)#i64 true) res ↔
      ∃ d, res = .Ok d ∧ value d = 0 :=
  equal_values _ _ (by decide +kernel) (by decide +kernel) res

-- Dividend smaller in magnitude than the divisor, each sign combination.
theorem small_pos_pos (res : ModuloResult) :
    Allowed (dec 1 0#i64 false) (dec 4 0#i64 false) res ↔ ∃ d, res = .Ok d ∧ value d = 1 := by
  have hv : remainder (value (dec 1 0#i64 false)) (value (dec 4 0#i64 false)) = 1 := by
    decide +kernel
  rw [allowed_ok_required _ _ (by decide +kernel), hv]
  exact fits_of _ 1 0 (by decide +kernel)

theorem small_neg_pos (res : ModuloResult) :
    Allowed (dec 1 0#i64 true) (dec 4 0#i64 false) res ↔ ∃ d, res = .Ok d ∧ value d = 3 := by
  have hv : remainder (value (dec 1 0#i64 true)) (value (dec 4 0#i64 false)) = 3 := by
    decide +kernel
  rw [allowed_ok_required _ _ (by decide +kernel), hv]
  exact fits_of _ 3 0 (by decide +kernel)

theorem small_pos_neg (res : ModuloResult) :
    Allowed (dec 1 0#i64 false) (dec 4 0#i64 true) res ↔ ∃ d, res = .Ok d ∧ value d = -3 := by
  have hv : remainder (value (dec 1 0#i64 false)) (value (dec 4 0#i64 true)) = -3 := by
    decide +kernel
  rw [allowed_ok_required _ _ (by decide +kernel), hv]
  exact fits_of _ 3 0 (by decide +kernel)

theorem small_neg_neg (res : ModuloResult) :
    Allowed (dec 1 0#i64 true) (dec 4 0#i64 true) res ↔ ∃ d, res = .Ok d ∧ value d = -1 := by
  have hv : remainder (value (dec 1 0#i64 true)) (value (dec 4 0#i64 true)) = -1 := by
    decide +kernel
  rw [allowed_ok_required _ _ (by decide +kernel), hv]
  exact fits_of _ 1 0 (by decide +kernel)

-- Exponents far apart.

/-- `modulo(1e-100, 2) = 1e-100`: the contract requires `Ok`. -/
theorem far_tiny_dividend (res : ModuloResult) :
    Allowed (dec 1 (-100)#i64 false) (dec 2 0#i64 false) res ↔
      ∃ d, res = .Ok d ∧ value d = 1 / 10 ^ 100 := by
  have hv : remainder (value (dec 1 (-100)#i64 false)) (value (dec 2 0#i64 false)) =
      1 / 10 ^ 100 := by decide +kernel
  rw [allowed_ok_required _ _ (by decide +kernel), hv]
  exact fits_of _ 1 (-100) (by decide +kernel)

/-- `modulo(1e-100, 3) = 1e-100`: the quotient is non-terminating; the contract requires `Ok`. -/
theorem far_tiny_dividend_3 (res : ModuloResult) :
    Allowed (dec 1 (-100)#i64 false) (dec 3 0#i64 false) res ↔
      ∃ d, res = .Ok d ∧ value d = 1 / 10 ^ 100 := by
  have hv : remainder (value (dec 1 (-100)#i64 false)) (value (dec 3 0#i64 false)) =
      1 / 10 ^ 100 := by decide +kernel
  rw [allowed_ok_required _ _ (by decide +kernel), hv]
  exact fits_of _ 1 (-100) (by decide +kernel)

/-- `modulo(3, 1e-100) = 0`: floor(a/b) = 3·10^100 has trailing-zero-free coefficient 3. -/
theorem far_tiny_divisor (res : ModuloResult) :
    Allowed (dec 3 0#i64 false) (dec 1 (-100)#i64 false) res ↔
      ∃ d, res = .Ok d ∧ value d = 0 := by
  have hv : remainder (value (dec 3 0#i64 false)) (value (dec 1 (-100)#i64 false)) = 0 := by
    decide +kernel
  rw [allowed_ok_required _ _ (by decide +kernel), hv]
  exact fits_of _ 0 0 (by decide +kernel)

/-- `modulo(-1e-100, 3) = 3 − 10^-100`: the exact remainder needs a 101-digit coefficient;
the contract requires `CoefficientOverflow`. -/
theorem far_final_overflow (res : ModuloResult) :
    Allowed (dec 1 (-100)#i64 true) (dec 3 0#i64 false) res ↔
      res = .Err .CoefficientOverflow := by
  apply allowed_final_overflow _ _ (by decide +kernel)
  exact not_fits_of _ (-99) (by decide +kernel)

/-- Same with the signs swapped: `modulo(1e-100, -3) = 10^-100 − 3`. -/
theorem far_final_overflow_neg (res : ModuloResult) :
    Allowed (dec 1 (-100)#i64 false) (dec 3 0#i64 true) res ↔
      res = .Err .CoefficientOverflow := by
  apply allowed_final_overflow _ _ (by decide +kernel)
  exact not_fits_of _ (-99) (by decide +kernel)

/-- A wide floor quotient and product do not prevent exact remainder success. -/
theorem far_wide_quotient (res : ModuloResult) :
    Allowed (dec 1 100#i64 false) (dec 3 0#i64 false) res ↔
      ∃ d, res = .Ok d ∧ value d = 1 := by
  have hv : remainder (value (dec 1 100#i64 false)) (value (dec 3 0#i64 false)) = 1 := by
    decide +kernel
  rw [allowed_ok_required _ _ (by decide +kernel), hv]
  exact fits_of _ 1 0 (by decide +kernel)

/-- A wide terminating quotient does not prevent exact remainder success. -/
theorem finite_wide_quotient (res : ModuloResult) :
    Allowed (dec 1 0#i64 false) (dec (2 ^ 255) 0#i64 false) res ↔
      ∃ d, res = .Ok d ∧ value d = 1 := by
  have hv : remainder (value (dec 1 0#i64 false)) (value (dec (2 ^ 255) 0#i64 false)) = 1 := by
    decide +kernel
  rw [allowed_ok_required _ _ (by decide +kernel), hv]
  exact fits_of _ 1 0 (by decide +kernel)

/-- An aligned temporary's width does not decide success: `modulo(1e-50, 1e50) = 1e-50`
must be `Ok`, although aligning 1e50 to exponent -50 gives the coefficient 10^100. -/
theorem aligned_width_irrelevant (res : ModuloResult) :
    Allowed (dec 1 (-50)#i64 false) (dec 1 50#i64 false) res ↔
      ∃ d, res = .Ok d ∧ value d = 1 / 10 ^ 50 := by
  have hv : remainder (value (dec 1 (-50)#i64 false)) (value (dec 1 50#i64 false)) =
      1 / 10 ^ 50 := by decide +kernel
  rw [allowed_ok_required _ _ (by decide +kernel), hv]
  exact fits_of _ 1 (-50) (by decide +kernel)

-- Representation independence: a stored zero with the sign flag set, and trailing zeros.
example (res : ModuloResult) :
    Allowed (dec 0 7#i64 true) (dec 5 0#i64 false) res ↔ ∃ d, res = .Ok d ∧ value d = 0 :=
  zero_dividend _ _ (by decide +kernel) (by decide +kernel) res

example (res : ModuloResult) :
    Allowed (dec 1200 (-2)#i64 false) (dec 50 (-1)#i64 false) res ↔
      ∃ d, res = .Ok d ∧ value d = 2 := by
  have h1 : value (dec 1200 (-2)#i64 false) = value (dec 12 0#i64 false) := by decide +kernel
  have h2 : value (dec 50 (-1)#i64 false) = value (dec 5 0#i64 false) := by decide +kernel
  have hv : remainder (value (dec 1200 (-2)#i64 false)) (value (dec 50 (-1)#i64 false)) = 2 := by
    decide +kernel
  rw [allowed_ok_required _ _ (by decide +kernel), hv]
  rw [h1, h2]
  exact fits_of _ 2 0 (by decide +kernel)

-- Forbidden implementations are rejected: a constant error, a constant zero.
example : ¬ Allowed (dec 12 0#i64 false) (dec 5 0#i64 false) (.Err .DivisionByZero) ∧
    ¬ Allowed (dec 12 0#i64 false) (dec 5 0#i64 false) (.Err .CoefficientOverflow) ∧
    ¬ Allowed (dec 12 0#i64 false) (dec 5 0#i64 false) (.Ok (dec 0 0#i64 false)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · obtain ⟨d, hd, hv⟩ := (dmn_12_5 _).1 h
    first
    | (cases hd; done)
    | (cases hd; revert hv; decide +kernel)

end Cases

end Feelite.DecimalModuloSpecIndependent
