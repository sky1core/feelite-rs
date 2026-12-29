import DecimalNormalForm
import PublicClassificationSpec
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Independent specification of the required results of
`number.decimal_text.classify_number` and `number.Number.from_exact`.

* DMN 1.6 "Semantics of literals and datatypes", subsection "number" (a number denotes the value p / 10^s; many pairs share one value).
* A public number is zero, or 10^-38 ≤ |v| < 10^38 with at most 38 significant,
  38 integer-part and 38 fractional digits, on the normalized exact value.
  Significant digits are the decimal digits of the normalized coefficient; fractional
  digits include leading zeros after the decimal point but exclude trailing zeros.
* Nonzero values outside that magnitude range or not exactly representable within
  those digit limits are `NUMBER_OVERFLOW`. Do not round or truncate to fit, and do
  not call a small value large. Equal logical values have the same public eligibility.
* The `DigitDomain` variants all report `NUMBER_OVERFLOW`. The error text must be
  true of the value: `Overflow` = "the numeric value is outside the supported range",
  `FractionalPrecision` = "numeric value exceeds supported fractional precision",
  `Precision` = "numeric value exceeds supported significant precision".
-/

open Aeneas Aeneas.Std feelite

namespace Feelite.PublicClassificationSpecIndependent

open RestatementView

abbrev DigitDomain := number.render_segments.DigitDomain
abbrev Classification := core.result.Result Unit DigitDomain
abbrev Decimal := feelite_decnum.fixed_exact.normalized.FixedExactDecimal

/-! ## Value of the inputs -/

/-- Little-endian base-2^64 value of a word list. -/
def limbsValue : List Std.U64 → ℕ
  | [] => 0
  | w :: ws => w.val + 2 ^ 64 * limbsValue ws

/-- The value of a `Uint256`. -/
def coefficientValue (c : feelite_decnum.Uint256) : ℕ := limbsValue c.val

/-- Agreement with the Verus `magnitude` (lib.rs: `a[0] + a[1]*weight(1) + a[2]*weight(2) + a[3]*weight(3)`). -/
theorem coefficientValue_eq_magnitude (c : feelite_decnum.Uint256) (w0 w1 w2 w3 : Std.U64)
    (h : c.val = [w0, w1, w2, w3]) :
    coefficientValue c =
      w0.val + w1.val * 18446744073709551616 + w2.val * 340282366920938463463374607431768211456
        + w3.val * 6277101735386680763835789423207666416102355444464034512896 := by
  simp only [coefficientValue, limbsValue, h]
  ring

/-- The exact number `c × 10^e`. -/
def valueOf (c : ℕ) (e : ℤ) : ℚ := (c : ℚ) * 10 ^ e

/-- The number `coefficient × 10^exponent` that `classify_number` classifies (sign irrelevant). -/
def exactValue (c : feelite_decnum.Uint256) (e : Std.I64) : ℚ := valueOf (coefficientValue c) e.val

/-- The signed value of a `FixedExactDecimal`. -/
def signedValue (d : Decimal) : ℚ :=
  (if d.negative then -1 else 1) * exactValue d.coefficient d.exponent

/-! ## The public-number contract on a rational value -/

/-- `q = m × 10^t` with `m` not divisible by 10: the normalized exact value. (`¬ 10 ∣ m` forces `m ≠ 0`.) -/
def IsNormalForm (q : ℚ) (m : ℤ) (t : ℤ) : Prop := ¬ (10 : ℤ) ∣ m ∧ q = (m : ℚ) * 10 ^ t

/-- Number of decimal digits of a natural number. -/
def digitCount (n : ℕ) : ℕ := (Nat.digits 10 n).length

/-- The public digit limit of each of the three bounds. -/
def publicDigits : ℕ := 38

/-- (1) violated: the normalized coefficient has more than 38 decimal digits. -/
def SignificantExceeds (q : ℚ) : Prop :=
  ∃ m t, IsNormalForm q m t ∧ publicDigits < digitCount m.natAbs

/-- (3) violated: with `q = m × 10^t` normalized, the digits after the point are `max 0 (-t)`
(leading zeros included, the last one is `m`'s non-zero last digit, no trailing zero). -/
def FractionalExceeds (q : ℚ) : Prop :=
  ∃ m t, IsNormalForm q m t ∧ (publicDigits : ℤ) < -t

/-- (2) violated: the integer part has more than 38 decimal digits. -/
def IntegerPartExceeds (q : ℚ) : Prop := publicDigits < digitCount ⌊|q|⌋.toNat

def MagnitudeInRange (q : ℚ) : Prop := (10 : ℚ) ^ (-38 : ℤ) ≤ |q| ∧ |q| < 10 ^ (38 : ℤ)

/-- The value satisfies all public numeric bounds. -/
def Publishable (q : ℚ) : Prop :=
  q = 0 ∨ (MagnitudeInRange q ∧ ¬ SignificantExceeds q ∧ ¬ IntegerPartExceeds q ∧
    ¬ FractionalExceeds q)

/-- Which classifications the sources allow for value `q`.
* `Ok` exactly when the value is publishable.
* Every error is `NUMBER_OVERFLOW`; an error is allowed exactly when the value is not publishable
  and the variant's public message is true of the value:
  - `Overflow` ("outside the supported range") is true of any non-publishable value:
    too small, too large, or not exactly representable within the allowed digits.
  - `FractionalPrecision`: true when bound (3) is exceeded.
  - `Precision`: true when bound (1) is exceeded.
  A small value must not be described as large. -/
def Allowed (q : ℚ) : Classification → Prop
  | .Ok () => Publishable q
  | .Err .Overflow => ¬ Publishable q
  | .Err .FractionalPrecision => ¬ Publishable q ∧ FractionalExceeds q
  | .Err .Precision => ¬ Publishable q ∧ SignificantExceeds q

/-! ## Targets -/

/-- `classify_number` returns (no panic, overflow or divergence) an allowed classification. -/
def ClassifyNumberTarget
    (f : feelite_decnum.Uint256 → Std.I64 → Result Classification) : Prop :=
  ∀ c e, ∃ r, f c e = Result.ok r ∧ Allowed (exactValue c e) r

/-- `from_exact` returns a `Number` whose stored `public_domain` is allowed for its input. -/
def FromExactTarget (f : number.WideSlots → Decimal → Result (number.Number × number.WideSlots)) : Prop :=
  ∀ slots d, ValidSlots slots →
    withSlots (f slots d) fun n => Allowed (signedValue d) (stored n).2

/-- The statements to be proved (or refuted) about the generated model. Not proved here. -/
def ClassifyNumberStatement : Prop := ClassifyNumberTarget number.decimal_text.classify_number
def FromExactStatement : Prop :=
  ClassifyNumberStatement → PublicClassificationSpec.I64ToI32Contract →
  ∀ slots d, ValidSlots slots → (¬ SelectsNarrow d → StoreValue) →
    Run (SelectsNarrow d ∨ ∃ classification,
      number.decimal_text.classify_number d.coefficient d.exponent = .ok classification ∧
      StoreReturnsAt slots ⟨d, classification⟩) (number.Number.from_exact slots d)
      (fun (n, out) => ValidSlots out ∧
        ∃ classification, n = encode (d, classification) ∧ Allowed (signedValue d) classification)

/-! ## Sanity: every value has an allowed classification; a publishable value has only `Ok` -/

theorem allowed_exists (q : ℚ) : ∃ r, Allowed q r := by
  by_cases h : Publishable q
  · exact ⟨.Ok (), h⟩
  · exact ⟨.Err .Overflow, h⟩

theorem allowed_publishable (q : ℚ) (r : Classification) (hp : Publishable q)
    (hr : Allowed q r) : r = .Ok () := by
  rcases r with ⟨⟩ | e
  · rfl
  · cases e <;> simp only [Allowed] at hr <;> tauto

/-! ## Uniqueness of the normal form -/

theorem normalForm_unique {q : ℚ} {m m' t t' : ℤ} (h : IsNormalForm q m t)
    (h' : IsNormalForm q m' t') : m = m' ∧ t = t' := by
  rcases le_total t t' with hle | hle
  · exact normalForm_unique_le hle h.1 (h.2.symm.trans h'.2)
  · have := normalForm_unique_le hle h'.1 (h'.2.symm.trans h.2)
    exact ⟨this.1.symm, this.2.symm⟩

/-! ## A normal form of `c × 10^e` (used only to decide the predicate) -/

/-- Removes trailing decimal zeros: `(m, k)` with `n = m × 10^k`. -/
def stripTens : ℕ → ℕ → ℕ × ℕ
  | 0, n => (n, 0)
  | fuel + 1, n =>
    if n ≠ 0 ∧ n % 10 = 0 then
      ((stripTens fuel (n / 10)).1, (stripTens fuel (n / 10)).2 + 1)
    else (n, 0)

theorem stripTens_eq (fuel n : ℕ) : n = (stripTens fuel n).1 * 10 ^ (stripTens fuel n).2 := by
  induction fuel generalizing n with
  | zero => simp [stripTens]
  | succ f ih =>
    simp only [stripTens]
    split_ifs with h
    · have := ih (n / 10)
      rw [pow_succ, ← mul_assoc, ← this]
      omega
    · simp

theorem stripTens_not_dvd (fuel n : ℕ) (hn : n ≠ 0) (hf : n ≤ fuel) :
    ¬ 10 ∣ (stripTens fuel n).1 := by
  induction fuel generalizing n with
  | zero => omega
  | succ f ih =>
    simp only [stripTens]
    split_ifs with h
    · exact ih (n / 10) (by omega) (by omega)
    · simp only
      omega

theorem valueOf_normalForm (c : ℕ) (e : ℤ) (hc : c ≠ 0) :
    IsNormalForm (valueOf c e) ((stripTens c c).1 : ℤ) (e + (stripTens c c).2) := by
  refine ⟨?_, ?_⟩
  · exact_mod_cast stripTens_not_dvd c c hc le_rfl
  · unfold valueOf
    conv_lhs => rw [stripTens_eq c c]
    push_cast
    rw [zpow_add₀ (by norm_num : (10 : ℚ) ≠ 0), zpow_natCast]
    ring

theorem valueOf_eq_zero (c : ℕ) (e : ℤ) : valueOf c e = 0 ↔ c = 0 := by
  unfold valueOf
  simp [ten_zpow_ne]

/-! ## Decidable restatement on `(c, e)` -/

theorem lt_digitCount_iff (n : ℕ) : publicDigits < digitCount n ↔ 10 ^ publicDigits ≤ n :=
  Nat.lt_digits_length_iff (by norm_num) n

theorem integerPartExceeds_iff (q : ℚ) : IntegerPartExceeds q ↔ (10 : ℚ) ^ (38 : ℤ) ≤ |q| := by
  unfold IntegerPartExceeds
  rw [lt_digitCount_iff, Int.le_toNat (Int.floor_nonneg.mpr (abs_nonneg q))]
  rw [Int.le_floor]
  norm_num [publicDigits]

theorem significantExceeds_iff {q : ℚ} {m t : ℤ} (h : IsNormalForm q m t) :
    SignificantExceeds q ↔ 10 ^ publicDigits ≤ m.natAbs := by
  rw [← lt_digitCount_iff]
  constructor
  · rintro ⟨m', t', h', hd⟩
    rw [(normalForm_unique h h').1]; exact hd
  · intro hd; exact ⟨m, t, h, hd⟩

theorem fractionalExceeds_iff {q : ℚ} {m t : ℤ} (h : IsNormalForm q m t) :
    FractionalExceeds q ↔ (publicDigits : ℤ) < -t := by
  constructor
  · rintro ⟨m', t', h', hd⟩
    rw [(normalForm_unique h h').2]; exact hd
  · intro hd; exact ⟨m, t, h, hd⟩

/-- `Publishable (valueOf c e)` computed through the normal form `stripTens c c`. -/
def PublishableC (c : ℕ) (e : ℤ) : Prop :=
  c = 0 ∨ (MagnitudeInRange (valueOf c e) ∧ ¬ 10 ^ publicDigits ≤ (stripTens c c).1 ∧
    ¬ (10 : ℚ) ^ (38 : ℤ) ≤ |valueOf c e| ∧ ¬ (publicDigits : ℤ) < -(e + (stripTens c c).2))

def AllowedC (c : ℕ) (e : ℤ) : Classification → Prop
  | .Ok () => PublishableC c e
  | .Err .Overflow => ¬ PublishableC c e
  | .Err .FractionalPrecision =>
    ¬ PublishableC c e ∧ (publicDigits : ℤ) < -(e + (stripTens c c).2)
  | .Err .Precision => ¬ PublishableC c e ∧ 10 ^ publicDigits ≤ (stripTens c c).1

instance (c : ℕ) (e : ℤ) : Decidable (PublishableC c e) := by
  unfold PublishableC MagnitudeInRange; infer_instance

instance (c : ℕ) (e : ℤ) : DecidablePred (AllowedC c e) := fun r => by
  rcases r with ⟨⟩ | d
  · unfold AllowedC; infer_instance
  · cases d <;> unfold AllowedC <;> infer_instance

theorem publishable_iff (c : ℕ) (e : ℤ) : Publishable (valueOf c e) ↔ PublishableC c e := by
  unfold Publishable PublishableC
  rw [valueOf_eq_zero]
  by_cases hc : c = 0
  · simp [hc]
  · have h := valueOf_normalForm c e hc
    rw [significantExceeds_iff h, fractionalExceeds_iff h, integerPartExceeds_iff]
    simp [hc]

theorem allowed_iff (c : ℕ) (e : ℤ) (r : Classification) :
    Allowed (valueOf c e) r ↔ AllowedC c e r := by
  rcases r with ⟨⟩ | d
  · exact publishable_iff c e
  · by_cases hc : c = 0
    · have hp : Publishable (valueOf c e) := Or.inl ((valueOf_eq_zero c e).mpr hc)
      have hpc : PublishableC c e := Or.inl hc
      cases d <;> simp only [Allowed, AllowedC] <;> tauto
    · have h := valueOf_normalForm c e hc
      cases d <;> simp only [Allowed, AllowedC, publishable_iff,
        significantExceeds_iff h, fractionalExceeds_iff h, Int.natAbs_natCast]

instance (c : ℕ) (e : ℤ) (r : Classification) : Decidable (Allowed (valueOf c e) r) :=
  decidable_of_iff _ (allowed_iff c e r).symm

/-! ## Sign does not matter -/

theorem isNormalForm_neg (q : ℚ) (m t : ℤ) : IsNormalForm (-q) (-m) t ↔ IsNormalForm q m t := by
  unfold IsNormalForm
  rw [Int.dvd_neg]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by push_cast at h2; linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by push_cast; rw [h2]; ring⟩

theorem significantExceeds_neg (q : ℚ) : SignificantExceeds (-q) ↔ SignificantExceeds q := by
  constructor
  · rintro ⟨m, t, h, hd⟩
    exact ⟨-m, t, (isNormalForm_neg q (-m) t).mp (by rw [neg_neg]; exact h), by simpa using hd⟩
  · rintro ⟨m, t, h, hd⟩
    exact ⟨-m, t, (isNormalForm_neg q m t).mpr h, by simpa using hd⟩

theorem fractionalExceeds_neg (q : ℚ) : FractionalExceeds (-q) ↔ FractionalExceeds q := by
  constructor
  · rintro ⟨m, t, h, hd⟩
    exact ⟨-m, t, (isNormalForm_neg q (-m) t).mp (by rw [neg_neg]; exact h), hd⟩
  · rintro ⟨m, t, h, hd⟩
    exact ⟨-m, t, (isNormalForm_neg q m t).mpr h, hd⟩

theorem publishable_neg (q : ℚ) : Publishable (-q) ↔ Publishable q := by
  unfold Publishable MagnitudeInRange IntegerPartExceeds
  rw [significantExceeds_neg, fractionalExceeds_neg, abs_neg, neg_eq_zero]

theorem allowed_neg (q : ℚ) (r : Classification) : Allowed (-q) r ↔ Allowed q r := by
  rcases r with ⟨⟩ | d
  · exact publishable_neg q
  · cases d <;> simp only [Allowed, publishable_neg, significantExceeds_neg, fractionalExceeds_neg]

/-- For `from_exact`, the allowed classifications of the signed value are those of `c × 10^e`. -/
theorem allowed_signedValue (d : Decimal) (r : Classification) :
    Allowed (signedValue d) r ↔ Allowed (exactValue d.coefficient d.exponent) r := by
  unfold signedValue
  split_ifs
  · rw [neg_one_mul, allowed_neg]
  · rw [one_mul]

/-! ## Examples (decided by the kernel)

`allowedVector c e` = whether (`Ok`, `Err Overflow`, `Err FractionalPrecision`, `Err Precision`)
is allowed for the value `c × 10^e`. Expected vectors derived by hand from the sources. -/

def allowedVector (c : ℕ) (e : ℤ) : Bool × Bool × Bool × Bool :=
  (decide (Allowed (valueOf c e) (.Ok ())),
   decide (Allowed (valueOf c e) (.Err .Overflow)),
   decide (Allowed (valueOf c e) (.Err .FractionalPrecision)),
   decide (Allowed (valueOf c e) (.Err .Precision)))

/-- Every example coefficient fits in a `Uint256`. -/
example : ∀ c ∈ [0, 1, 10 ^ 38 - 1, 10 ^ 38, 11, 100, 123456789012345678901234567890123456789,
    2 * 10 ^ 38 - 1, 10 ^ 77, 2 ^ 256 - 1], c < 2 ^ 256 := by decide +kernel

-- 0 × 10^100, 0 × 10^-100: zero is publishable whatever the exponent.
example : allowedVector 0 100 = (true, false, false, false) := by decide +kernel
example : allowedVector 0 (-100) = (true, false, false, false) := by decide +kernel
-- 1
example : allowedVector 1 0 = (true, false, false, false) := by decide +kernel
-- 10^38 - 1: 38 digits, below 10^38.
example : allowedVector (10 ^ 38 - 1) 0 = (true, false, false, false) := by decide +kernel
-- 10^38: magnitude bound; one significant digit, no fractional digit, so only `Overflow`.
example : allowedVector (10 ^ 38) 0 = (false, true, false, false) := by decide +kernel
-- 10^-38: smallest positive public magnitude, 38 fractional digits.
example : allowedVector 1 (-38) = (true, false, false, false) := by decide +kernel
-- 10^-39: below 10^-38 and 39 fractional digits.
example : allowedVector 1 (-39) = (false, true, true, false) := by decide +kernel
-- 1.1 × 10^-38 = 11 × 10^-39: magnitude in range, 39 fractional digits.
example : allowedVector 11 (-39) = (false, true, true, false) := by decide +kernel
-- 100 × 10^-2 = 1: trailing zeros of the representation do not count.
example : allowedVector 100 (-2) = (true, false, false, false) := by decide +kernel
-- a 39-digit integer: ≥ 10^38 and 39 significant digits.
example : allowedVector 123456789012345678901234567890123456789 0 =
    (false, true, false, true) := by decide +kernel
-- 0.(38 nines): 38 significant and 38 fractional digits.
example : allowedVector (10 ^ 38 - 1) (-38) = (true, false, false, false) := by decide +kernel
-- 1.(38 nines): magnitude in range, 38 fractional digits, 39 significant digits.
example : allowedVector (2 * 10 ^ 38 - 1) (-38) = (false, true, false, true) := by decide +kernel
-- 10^77 × 10^-77 = 1: the 78-digit stored coefficient is not the normalized one.
example : allowedVector (10 ^ 77) (-77) = (true, false, false, false) := by decide +kernel
-- (2^256 - 1) × 10^-39 ≈ 1.158 × 10^38: ≥ 10^38, 39 fractional digits, 78 significant digits.
example : allowedVector (2 ^ 256 - 1) (-39) = (false, true, true, true) := by decide +kernel

/-- The last example through an actual `Uint256` (all four limbs `2^64 - 1`) and `I64`. -/
example : coefficientValue
    (Std.Array.make 4#usize [18446744073709551615#u64, 18446744073709551615#u64,
      18446744073709551615#u64, 18446744073709551615#u64]) = 2 ^ 256 - 1 := by decide +kernel

end Feelite.PublicClassificationSpecIndependent
