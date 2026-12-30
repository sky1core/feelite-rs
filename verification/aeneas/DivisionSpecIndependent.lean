import DivisionSpec
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Independent specification of the required result of
`feelite_decnum::fixed_division::wide::divide_fixed(a, b, kind)`.

The numerical quotient is specified on exact rational values. Division by zero returns
an error; `div` requires an exact finite quotient. The floor and ceiling modes round directly
to an integer, and the half-even mode rounds at a scale from 0 through 38.
The public digit limits apply only at publication. Changed rounded results outside
the mode-specific magnitude bounds are unrepresentable at the division kernel.
* DMN 1.6 Table 60, numeric operands and the `e1 / e2` column; FEEL number semantics
  (rounding ties to even); Table 77 entries `decimal`, `floor`, and `ceiling`.
-/

open Aeneas Aeneas.Std
open feelite_decnum

namespace Feelite.DivisionSpecIndependent

open Feelite.DivisionSpec (resultView)

abbrev Decimal := fixed_exact.normalized.FixedExactDecimal
abbrev Kind := fixed_division.CompactDivisionKind
abbrev DivError := fixed_division.CompactDivisionError
abbrev DivResult := core.result.Result Decimal DivError

/-! ## 1. Value of a stored number -/

/-- Little-endian base-2^64 value of a word list (Verus `prefix` and `weight`). -/
def limbsValue : List Std.U64 → ℕ
  | [] => 0
  | w :: ws => w.val + 2 ^ 64 * limbsValue ws

/-- The coefficient as a natural number (Verus `magnitude`). -/
def coefficientValue (d : Decimal) : ℕ := limbsValue d.coefficient.val

/-- The exponential form uses a signed 64-bit decimal exponent. A zero coefficient has
value 0 regardless of the sign flag; zero has no distinct negative value. -/
def value (d : Decimal) : ℚ :=
  (if d.negative then -1 else 1) * (coefficientValue d : ℚ) * (10 : ℚ) ^ d.exponent.val

/-! ## 2. Mathematical notions used by the sources -/

/-- An exact division with a non-terminating quotient, such as 1/3, is an error. -/
def IsFiniteDecimal (q : ℚ) : Prop := ∃ c : ℕ, ∃ e : ℤ, |q| = c * 10 ^ e

/-- Kernel storability means some representation has a coefficient below 2^256 and a
signed 64-bit exponent. Test existence of a representation, not the width of a temporary;
a trailing zero may be necessary at the exponent limit. The separate evaluator limit of
76 normalized significant, integer-part and fractional digits is not this predicate. -/
def Storable (r : ℚ) : Prop := ∃ d : Decimal, value d = r

/-- Half-even uses the nearest integer and breaks ties toward the even neighbour
(DMN 1.6 FEEL number semantics and Table 77, `decimal(2.5, 0) = 2`). -/
def HalfEvenNearest (x : ℚ) (n : ℤ) : Prop :=
  |x - n| < 1 / 2 ∨ (|x - n| = 1 / 2 ∧ Even n)

/-- `DecimalScale` admits only 0 through 38. The extracted `U8` does not enforce the
constructor invariant, so the target states it explicitly. -/
def KindValid : Kind → Prop
  | .HalfEven s => s.val ≤ 38
  | _ => True

/-- `Exact` requires a finite quotient; `Floor` and `Ceil` round the exact quotient
toward negative and positive infinity without prior decimal rounding. `HalfEven s`
rounds at quantum 10⁻ˢ even for a non-terminating quotient. -/
def RequiredValue : Kind → ℚ → ℚ → Prop
  | .Exact, q, r => IsFiniteDecimal q ∧ r = q
  | .Floor, q, r => r = (⌊q⌋ : ℚ)
  | .Ceil, q, r => r = (⌈q⌉ : ℚ)
  | .HalfEven s, q, r => ∃ n : ℤ, HalfEvenNearest (q * 10 ^ s.val) n ∧ r = n / 10 ^ s.val

/-! ## 3. Division kernel boundary -/

/-- When rounding changes the value and the result reaches this magnitude, the kernel returns `Unrepresentable`. -/
def RoundingOutOfRange (kind : Kind) (x : ℚ) : Prop :=
  ∃ r, RequiredValue kind x r ∧ x ≠ r ∧
    match kind with
    | .Exact => False
    | .Floor | .Ceil => (2 : ℚ) ^ 256 ≤ |r|
    | .HalfEven scale => (10 : ℚ) ^ (76 - (scale.val : Int)) ≤ |r|

/-- The in-range result requires the exact required value in a stored representation;
zero divisor, nonterminating exact quotient, and nonstorable required value
are distinct errors. -/
def Allowed (a b : Decimal) (k : Kind) : DivResult → Prop
  | .Ok d =>
      value b ≠ 0 ∧ RequiredValue k (value a / value b) (value d)
  | .Err .ZeroDivisor => value b = 0
  | .Err .NonTerminating =>
      value b ≠ 0 ∧ k = .Exact ∧ ¬ IsFiniteDecimal (value a / value b)
  | .Err .Unrepresentable =>
      value b ≠ 0 ∧ ∃ r, RequiredValue k (value a / value b) r ∧ ¬ Storable r

/-- Every input and valid kind returns outer `ok`. Outside the changed-rounding range,
its inner result must be `Unrepresentable`; otherwise it must satisfy `Allowed`. -/
def TargetFor (f : Decimal → Decimal → Kind → Result DivisionSpec.RawDivisionResult) : Prop :=
  ∀ a b k, KindValid k → ∃ res, f a b k = Result.ok res ∧
    (RoundingOutOfRange k (value a / value b) → res = .Err .Unrepresentable) ∧
    (¬ RoundingOutOfRange k (value a / value b) → Allowed a b k (resultView res))

def Target : Prop := TargetFor DivisionSpec.run

/-! ## 4. Equal input values give identical results

The result and its representation must not depend on the operands' stored forms,
normalization order or calculation path. `CohortTarget` expresses identical returned
results. `CohortValueTarget` is its weaker consequence (`cohort_imp_value`): the same
outer outcome, the same error variant or equal successful values. Neither fixes a
particular output representation. -/

def CohortTargetFor (f : Decimal → Decimal → Kind → Result DivisionSpec.RawDivisionResult) : Prop :=
  ∀ a a' b b' k, KindValid k → value a = value a' → value b = value b' →
    ∃ res res', f a b k = .ok res ∧ f a' b' k = .ok res' ∧ res = res'

def SameOutcome : DivResult → DivResult → Prop
  | .Ok d, .Ok d' => value d = value d'
  | .Err e, .Err e' => e = e'
  | _, _ => False

def CohortValueTargetFor (f : Decimal → Decimal → Kind → Result DivisionSpec.RawDivisionResult) : Prop :=
  ∀ a a' b b' k, KindValid k → value a = value a' → value b = value b' →
    ∀ res, f a b k = Result.ok res → ∃ res', f a' b' k = Result.ok res' ∧ SameOutcome (resultView res) (resultView res')

def CohortTarget : Prop := CohortTargetFor DivisionSpec.run

def CohortValueTarget : Prop := CohortValueTargetFor DivisionSpec.run

theorem sameOutcome_refl (r : DivResult) : SameOutcome r r := by
  cases r <;> simp [SameOutcome]

theorem cohort_imp_value (f : Decimal → Decimal → Kind → Result DivisionSpec.RawDivisionResult)
    (h : CohortTargetFor f) : CohortValueTargetFor f := by
  intro a a' b b' k hk ha hb res hres
  obtain ⟨r, r', h1, h2, same⟩ := h a a' b b' k hk ha hb
  have eq := Result.ok_injective (h1.symm.trans hres)
  refine ⟨res, ?_, sameOutcome_refl (resultView res)⟩
  rw [← eq, same]
  exact h2

/-! ## 5. Facts about stored values -/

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

theorem coefficientValue_lt (d : Decimal) : coefficientValue d < 2 ^ 256 := by
  have h := limbsValue_lt d.coefficient.val
  have hl : d.coefficient.val.length = 4 := by simp
  rw [hl] at h
  simpa [coefficientValue] using h

theorem abs_value (d : Decimal) :
    |value d| = (coefficientValue d : ℚ) * 10 ^ d.exponent.val := by
  unfold value
  have h : (0 : ℚ) ≤ (coefficientValue d : ℚ) * 10 ^ d.exponent.val := by positivity
  split
  · rw [show (-1 : ℚ) * coefficientValue d * 10 ^ d.exponent.val =
      -((coefficientValue d : ℚ) * 10 ^ d.exponent.val) by ring, abs_neg, abs_of_nonneg h]
  · rw [show (1 : ℚ) * coefficientValue d * 10 ^ d.exponent.val =
      (coefficientValue d : ℚ) * 10 ^ d.exponent.val by ring, abs_of_nonneg h]

theorem value_eq_zero_iff (d : Decimal) : value d = 0 ↔ coefficientValue d = 0 := by
  rw [← abs_eq_zero, abs_value]
  have : (10 : ℚ) ^ d.exponent.val ≠ 0 := by positivity
  simp [this]

theorem exponent_bounds (d : Decimal) :
    -2 ^ 63 ≤ d.exponent.val ∧ d.exponent.val < 2 ^ 63 := by
  have h := IScalar.hBounds d.exponent
  simpa [IScalarTy.numBits] using h

theorem u64_mod_bound (x : ℕ) : x % 2 ^ 64 < 2 ^ UScalarTy.U64.numBits := by
  simpa [UScalarTy.numBits] using Nat.mod_lt x (by norm_num : (0 : ℕ) < 2 ^ 64)

/-- Construction of a stored number from coefficient, exponent and sign. -/
def mkDecimal (c : ℕ) (_hc : c < 2 ^ 256) (e : ℤ) (he : -2 ^ 63 ≤ e ∧ e < 2 ^ 63)
    (neg : Bool) : Decimal where
  coefficient := Array.from
    [UScalar.ofNatCore (c % 2 ^ 64) (u64_mod_bound c),
     UScalar.ofNatCore (c / 2 ^ 64 % 2 ^ 64) (u64_mod_bound (c / 2 ^ 64)),
     UScalar.ofNatCore (c / 2 ^ 128 % 2 ^ 64) (u64_mod_bound (c / 2 ^ 128)),
     UScalar.ofNatCore (c / 2 ^ 192 % 2 ^ 64) (u64_mod_bound (c / 2 ^ 192))]
    (by simp)
  exponent := IScalar.ofIntCore e (by simpa [IScalarTy.numBits] using he)
  negative := neg

theorem coefficientValue_mkDecimal (c : ℕ) (hc : c < 2 ^ 256) (e : ℤ)
    (he : -2 ^ 63 ≤ e ∧ e < 2 ^ 63) (neg : Bool) :
    coefficientValue (mkDecimal c hc e he neg) = c := by
  simp only [coefficientValue, mkDecimal, Array.from_val, limbsValue]
  simp only [UScalar.ofNatCore_val_eq]
  omega

theorem value_mkDecimal (c : ℕ) (hc : c < 2 ^ 256) (e : ℤ)
    (he : -2 ^ 63 ≤ e ∧ e < 2 ^ 63) (neg : Bool) :
    value (mkDecimal c hc e he neg) = (if neg then -1 else 1) * (c : ℚ) * 10 ^ e := by
  have h1 := coefficientValue_mkDecimal c hc e he neg
  have h2 : (mkDecimal c hc e he neg).exponent.val = e := by
    simp only [mkDecimal]
    exact IScalar.ofInt_val_eq _
  simp only [value, h1, h2]
  rfl

/-- Kernel storage requires a coefficient below 2^256 and an exponent in the signed
64-bit range, without requiring that every equivalent representation fit. -/
theorem storable_iff (r : ℚ) :
    Storable r ↔ ∃ c : ℕ, c < 2 ^ 256 ∧ ∃ e : ℤ, (-2 ^ 63 ≤ e ∧ e < 2 ^ 63) ∧ |r| = c * 10 ^ e := by
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨coefficientValue d, coefficientValue_lt d, d.exponent.val, exponent_bounds d,
      abs_value d⟩
  · rintro ⟨c, hc, e, he, h⟩
    refine ⟨mkDecimal c hc e he (decide (r < 0)), ?_⟩
    rw [value_mkDecimal]
    rcases lt_or_ge r 0 with hr | hr
    · rw [abs_of_neg hr] at h
      simp [hr]
      linarith
    · rw [abs_of_nonneg hr] at h
      simp [not_lt.mpr hr]
      linarith

theorem storable_of (r : ℚ) (c : ℕ) (hc : c < 2 ^ 256) (e : ℤ) (he : -2 ^ 63 ≤ e ∧ e < 2 ^ 63)
    (h : |r| = c * 10 ^ e) : Storable r :=
  (storable_iff r).2 ⟨c, hc, e, he, h⟩

theorem storable_zero : Storable 0 := storable_of 0 0 (by norm_num) 0 (by norm_num) (by simp)

/-! ## 6. Well-definedness of the required value -/

theorem halfEven_unique (x : ℚ) (n m : ℤ) (hn : HalfEvenNearest x n) (hm : HalfEvenNearest x m) :
    n = m := by
  have key : ∀ n m : ℤ, |x - n| ≤ 1 / 2 → |x - m| ≤ 1 / 2 →
      (|x - n| < 1 / 2 ∨ |x - m| < 1 / 2) → n = m := by
    intro n m h1 h2 h3
    have hlt : |((n - m : ℤ) : ℚ)| < 1 := by
      have : ((n - m : ℤ) : ℚ) = (x - m) - (x - n) := by push_cast; ring
      rw [this]
      calc |(x - m) - (x - n)| ≤ |x - m| + |x - n| := abs_sub _ _
        _ < 1 := by rcases h3 with h3 | h3 <;> linarith
    have : |n - m| < 1 := by exact_mod_cast hlt
    rw [abs_lt] at this
    omega
  rcases hn with hn | ⟨hn, en⟩ <;> rcases hm with hm | ⟨hm, em⟩
  · exact key n m hn.le hm.le (Or.inl hn)
  · exact key n m hn.le hm.le (Or.inl hn)
  · exact key n m hn.le hm.le (Or.inr hm)
  · have hle : |((n - m : ℤ) : ℚ)| ≤ 1 := by
      have : ((n - m : ℤ) : ℚ) = (x - m) - (x - n) := by push_cast; ring
      rw [this]
      calc |(x - m) - (x - n)| ≤ |x - m| + |x - n| := abs_sub _ _
        _ = 1 := by rw [hn, hm]; norm_num
    have : |n - m| ≤ 1 := by exact_mod_cast hle
    rw [abs_le] at this
    obtain ⟨i, hi⟩ := en
    obtain ⟨j, hj⟩ := em
    omega

theorem halfEven_exists (x : ℚ) : ∃ n : ℤ, HalfEvenNearest x n := by
  set f := x - ⌊x⌋ with hf
  have h0 : 0 ≤ f := Int.fract_nonneg x
  have h1 : f < 1 := Int.fract_lt_one x
  rcases lt_trichotomy f (1 / 2) with h | h | h
  · refine ⟨⌊x⌋, Or.inl ?_⟩
    rw [abs_of_nonneg h0]; exact h
  · rcases Int.even_or_odd ⌊x⌋ with he | ho
    · refine ⟨⌊x⌋, Or.inr ⟨?_, he⟩⟩
      rw [abs_of_nonneg h0]; exact h
    · refine ⟨⌊x⌋ + 1, Or.inr ⟨?_, Int.even_add_one.mpr (Int.not_even_iff_odd.mpr ho)⟩⟩
      have : x - ((⌊x⌋ + 1 : ℤ) : ℚ) = f - 1 := by push_cast; rw [hf]; ring
      rw [this, abs_of_neg (by linarith)]; linarith
  · refine ⟨⌊x⌋ + 1, Or.inl ?_⟩
    have : x - ((⌊x⌋ + 1 : ℤ) : ℚ) = f - 1 := by push_cast; rw [hf]; ring
    rw [this, abs_of_neg (by linarith)]; linarith

theorem requiredValue_unique (k : Kind) (q r r' : ℚ) (h : RequiredValue k q r)
    (h' : RequiredValue k q r') : r = r' := by
  cases k with
  | Exact => exact h.2.trans h'.2.symm
  | Floor => exact h.trans h'.symm
  | Ceil => exact h.trans h'.symm
  | HalfEven s =>
    obtain ⟨n, hn, rfl⟩ := h
    obtain ⟨m, hm, rfl⟩ := h'
    rw [halfEven_unique _ n m hn hm]

theorem allowed_total (a b : Decimal) (k : Kind) :
    ∃ res, Allowed a b k res := by
  classical
  by_cases hb : value b = 0
  · exact ⟨.Err .ZeroDivisor, hb⟩
  have hreq : (∃ r, RequiredValue k (value a / value b) r) ∨
      (k = .Exact ∧ ¬ IsFiniteDecimal (value a / value b)) := by
    cases k with
    | Exact =>
      by_cases hf : IsFiniteDecimal (value a / value b)
      · exact Or.inl ⟨_, hf, rfl⟩
      · exact Or.inr ⟨rfl, hf⟩
    | Floor => exact Or.inl ⟨_, rfl⟩
    | Ceil => exact Or.inl ⟨_, rfl⟩
    | HalfEven s =>
      obtain ⟨n, hn⟩ := halfEven_exists (value a / value b * 10 ^ s.val)
      exact Or.inl ⟨_, n, hn, rfl⟩
  rcases hreq with ⟨r, hr⟩ | ⟨hk, hf⟩
  · by_cases hs : Storable r
    · obtain ⟨d, hd⟩ := hs
      exact ⟨.Ok d, hb, hd ▸ hr⟩
    · exact ⟨.Err .Unrepresentable, hb, r, hr, hs⟩
  · exact ⟨.Err .NonTerminating, hb, hk, hf⟩

/-! ## 7. Characterisations used by the checks -/

theorem allowed_iff_zeroDivisor (a b : Decimal) (k : Kind) (res : DivResult)
    (hb : value b = 0) : Allowed a b k res ↔ res = .Err .ZeroDivisor := by
  rcases res with d | e
  · simp [Allowed, hb]
  · cases e <;> simp [Allowed, hb]

theorem allowed_iff_ok (a b : Decimal) (k : Kind) (res : DivResult) (r : ℚ)
    (hb : value b ≠ 0) (hr : RequiredValue k (value a / value b) r) (hs : Storable r) :
    Allowed a b k res ↔ ∃ d, res = .Ok d ∧ value d = r := by
  rcases res with d | e
  · simp only [Allowed, core.result.Result.Ok.injEq, exists_eq_left']
    constructor
    · rintro ⟨-, h⟩; exact requiredValue_unique k _ _ _ h hr
    · rintro rfl; exact ⟨hb, hr⟩
  · cases e with
    | ZeroDivisor => simp [Allowed, hb]
    | NonTerminating =>
      simp only [Allowed, reduceCtorEq, false_and, exists_false, iff_false, not_and]
      intro _ hk; subst hk; exact not_not.mpr hr.1
    | Unrepresentable =>
      simp only [Allowed, reduceCtorEq, false_and, exists_false, iff_false, not_and,
        not_exists]
      intro _ r' hr'
      rw [requiredValue_unique k _ _ _ hr' hr]
      tauto

theorem allowed_iff_unrepresentable (a b : Decimal) (k : Kind)
    (res : DivResult) (r : ℚ) (hb : value b ≠ 0) (hr : RequiredValue k (value a / value b) r)
    (hbad : ¬ Storable r) :
    Allowed a b k res ↔ res = .Err .Unrepresentable := by
  rcases res with d | e
  · simp only [Allowed, reduceCtorEq, iff_false, not_and]
    intro _ hd
    have := requiredValue_unique k _ _ _ hd hr
    exact hbad ⟨d, this⟩
  · cases e with
    | ZeroDivisor => simp [Allowed, hb]
    | NonTerminating =>
      simp only [Allowed]
      constructor
      · rintro ⟨-, hk, hf⟩; subst hk; exact absurd hr.1 hf
      · intro h; cases h
    | Unrepresentable => simp only [Allowed, iff_true]; exact ⟨hb, r, hr, hbad⟩

theorem allowed_iff_nonTerminating (a b : Decimal) (res : DivResult)
    (hb : value b ≠ 0) (hf : ¬ IsFiniteDecimal (value a / value b)) :
    Allowed a b .Exact res ↔ res = .Err .NonTerminating := by
  rcases res with d | e
  · simp [Allowed, RequiredValue, hf]
  · cases e with
    | ZeroDivisor => simp [Allowed, hb]
    | NonTerminating => simp [Allowed, hb, hf]
    | Unrepresentable =>
      simp only [Allowed, RequiredValue]
      constructor
      · rintro ⟨-, r, hr, -⟩; exact absurd hr.1 hf
      · intro h; cases h

/-! ## 8. Checks

Each check quantifies over all stored inputs with the given values (every sign flag, coefficient
and exponent with that value). -/

/-- Exact division of 1/3 has no finite decimal result. -/
theorem not_finite_one_third : ¬ IsFiniteDecimal (1 / 3) := by
  rintro ⟨c, e, h⟩
  rw [abs_of_pos (by norm_num)] at h
  rcases e with k | k
  · have h' : ((1 : ℕ) : ℚ) = ((3 * (c * 10 ^ k) : ℕ) : ℚ) := by
      push_cast; rw [Int.ofNat_eq_natCast, zpow_natCast] at h; linarith [h]
    have := Nat.cast_injective h'
    omega
  · rw [zpow_negSucc] at h
    have hp : (0 : ℚ) < 10 ^ (k + 1) := by positivity
    have h' : ((10 ^ (k + 1) : ℕ) : ℚ) = ((3 * c : ℕ) : ℚ) := by
      push_cast; field_simp at h; linarith [h]
    have h3 : 3 ∣ 10 ^ (k + 1) := ⟨c, Nat.cast_injective h'⟩
    have := Nat.prime_three.dvd_of_dvd_pow h3
    omega

theorem check_one_third_exact (a b : Decimal) (ha : value a = 1) (hb : value b = 3)
    (res : DivResult) : Allowed a b .Exact res ↔ res = .Err .NonTerminating :=
  allowed_iff_nonTerminating a b res (by rw [hb]; norm_num)
      (by rw [ha, hb]; exact not_finite_one_third)

/-- 1/8, `Exact` = 0.125. -/
theorem check_one_eighth_exact (a b : Decimal) (ha : value a = 1) (hb : value b = 8)
    (res : DivResult) : Allowed a b .Exact res ↔ ∃ d, res = .Ok d ∧ value d = 1 / 8 := by
  have h125 : |(1 / 8 : ℚ)| = ((125 : ℕ) : ℚ) * 10 ^ (-3 : ℤ) := by norm_num
  refine allowed_iff_ok a b .Exact res (1 / 8) (by rw [hb]; norm_num) ?_
      (storable_of _ 125 (by norm_num) (-3) (by norm_num) h125)
  rw [ha, hb]
  exact ⟨⟨125, -3, h125⟩, rfl⟩

/-- A shared form for the integer-valued checks of `Floor`, `Ceil` and `HalfEven`. -/
theorem check_nonExact (a b : Decimal) (k : Kind)
    (res : DivResult) (r : ℚ) (hb : value b ≠ 0) (hr : RequiredValue k (value a / value b) r)
    (hs : Storable r) : Allowed a b k res ↔ ∃ d, res = .Ok d ∧ value d = r :=
  allowed_iff_ok a b k res r hb hr hs

theorem storable_int (n : ℤ) (hn : n.natAbs < 2 ^ 256) : Storable (n : ℚ) :=
  storable_of _ n.natAbs hn 0 (by norm_num) (by simp [Nat.cast_natAbs])

/-- 7/2: `Floor` = 3. -/
theorem check_floor_7_2 (a b : Decimal) (ha : value a = 7) (hb : value b = 2) (res : DivResult) :
    Allowed a b .Floor res ↔ ∃ d, res = .Ok d ∧ value d = 3 := by
  have hr : RequiredValue .Floor (value a / value b) 3 := by
    show (3 : ℚ) = (⌊value a / value b⌋ : ℚ)
    rw [ha, hb, show ⌊(7 : ℚ) / 2⌋ = 3 by rw [Int.floor_eq_iff]; norm_num]; norm_num
  exact check_nonExact a b _ res 3 (by rw [hb]; norm_num) hr
    (by exact_mod_cast storable_int 3 (by norm_num))

/-- 7/2: `Ceil` = 4. -/
theorem check_ceil_7_2 (a b : Decimal) (ha : value a = 7) (hb : value b = 2) (res : DivResult) :
    Allowed a b .Ceil res ↔ ∃ d, res = .Ok d ∧ value d = 4 := by
  have hr : RequiredValue .Ceil (value a / value b) 4 := by
    show (4 : ℚ) = (⌈value a / value b⌉ : ℚ)
    rw [ha, hb, show ⌈(7 : ℚ) / 2⌉ = 4 by rw [Int.ceil_eq_iff]; norm_num]; norm_num
  exact check_nonExact a b _ res 4 (by rw [hb]; norm_num) hr
    (by exact_mod_cast storable_int 4 (by norm_num))

/-- −7/2: `Floor` = −4. -/
theorem check_floor_neg_7_2 (a b : Decimal) (ha : value a = -7) (hb : value b = 2)
    (res : DivResult) : Allowed a b .Floor res ↔ ∃ d, res = .Ok d ∧ value d = -4 := by
  have hr : RequiredValue .Floor (value a / value b) (-4) := by
    show (-4 : ℚ) = (⌊value a / value b⌋ : ℚ)
    rw [ha, hb, show ⌊(-7 : ℚ) / 2⌋ = -4 by rw [Int.floor_eq_iff]; norm_num]; norm_num
  exact check_nonExact a b _ res (-4) (by rw [hb]; norm_num) hr
    (by exact_mod_cast storable_int (-4) (by norm_num))

/-- −7/2: `Ceil` = −3. -/
theorem check_ceil_neg_7_2 (a b : Decimal) (ha : value a = -7) (hb : value b = 2)
    (res : DivResult) : Allowed a b .Ceil res ↔ ∃ d, res = .Ok d ∧ value d = -3 := by
  have hr : RequiredValue .Ceil (value a / value b) (-3) := by
    show (-3 : ℚ) = (⌈value a / value b⌉ : ℚ)
    rw [ha, hb, show ⌈(-7 : ℚ) / 2⌉ = -3 by rw [Int.ceil_eq_iff]; norm_num]; norm_num
  exact check_nonExact a b _ res (-3) (by rw [hb]; norm_num) hr
    (by exact_mod_cast storable_int (-3) (by norm_num))

/-- 5/2: `HalfEven(0)` = 2 (tie, even neighbour). -/
theorem check_halfEven0_5_2 (a b : Decimal) (s : DecimalScale) (hs : s.val = 0)
    (ha : value a = 5) (hb : value b = 2) (res : DivResult) :
    Allowed a b (.HalfEven s) res ↔ ∃ d, res = .Ok d ∧ value d = 2 := by
  have hr : RequiredValue (.HalfEven s) (value a / value b) 2 :=
    ⟨2, Or.inr ⟨by rw [ha, hb, hs]; norm_num [abs_of_pos], by decide⟩, by rw [hs]; norm_num⟩
  exact check_nonExact a b _ res 2
    (by rw [hb]; norm_num) hr (by exact_mod_cast storable_int 2 (by norm_num))

/-- 7/2: `HalfEven(0)` = 4 (tie, even neighbour). -/
theorem check_halfEven0_7_2 (a b : Decimal) (s : DecimalScale) (hs : s.val = 0)
    (ha : value a = 7) (hb : value b = 2) (res : DivResult) :
    Allowed a b (.HalfEven s) res ↔ ∃ d, res = .Ok d ∧ value d = 4 := by
  have hr : RequiredValue (.HalfEven s) (value a / value b) 4 :=
    ⟨4, Or.inr ⟨by rw [ha, hb, hs]; norm_num [abs_of_neg], by decide⟩, by rw [hs]; norm_num⟩
  exact check_nonExact a b _ res 4
    (by rw [hb]; norm_num) hr (by exact_mod_cast storable_int 4 (by norm_num))

/-- 1/3: `HalfEven(2)` = 0.33. -/
theorem check_halfEven2_1_3 (a b : Decimal) (s : DecimalScale) (hs : s.val = 2)
    (ha : value a = 1) (hb : value b = 3) (res : DivResult) :
    Allowed a b (.HalfEven s) res ↔ ∃ d, res = .Ok d ∧ value d = 33 / 100 := by
  have hr : RequiredValue (.HalfEven s) (value a / value b) (33 / 100) :=
    ⟨33, Or.inl (by rw [ha, hb, hs]; norm_num [abs_of_pos]), by rw [hs]; norm_num⟩
  exact check_nonExact a b _ res (33 / 100)
    (by rw [hb]; norm_num) hr
    (storable_of _ 33 (by norm_num) (-2) (by norm_num) (by norm_num))

/-- Zero divisor: any sign flag, any exponent, any dividend, any kind → `ZeroDivisor`. -/
theorem check_zero_divisor (a b : Decimal) (k : Kind) (hb : coefficientValue b = 0)
    (res : DivResult) : Allowed a b k res ↔ res = .Err .ZeroDivisor :=
  allowed_iff_zeroDivisor a b k res ((value_eq_zero_iff b).2 hb)

/-- Zero dividend, nonzero divisor: every kind returns `Ok` with value 0. -/
theorem check_zero_dividend (a b : Decimal) (k : Kind) (ha : coefficientValue a = 0)
    (hb : coefficientValue b ≠ 0) (res : DivResult) :
    Allowed a b k res ↔ ∃ d, res = .Ok d ∧ value d = 0 := by
  have ha' : value a = 0 := (value_eq_zero_iff a).2 ha
  have hb' : value b ≠ 0 := fun h => hb ((value_eq_zero_iff b).1 h)
  have hr : RequiredValue k (value a / value b) 0 := by
    rw [ha', zero_div]
    cases k with
    | Exact => exact ⟨⟨0, 0, by simp⟩, rfl⟩
    | Floor => simp [RequiredValue]
    | Ceil => simp [RequiredValue]
    | HalfEven s => exact ⟨0, Or.inl (by norm_num), by simp⟩
  exact allowed_iff_ok a b k res 0 hb' hr storable_zero

/-- Floor(1 − 10^−39, 1) = 0: no decimal rounding precedes the integer step. -/
theorem check_floor_just_below_one (a b : Decimal) (ha : value a = 1 - 10 ^ (-39 : ℤ))
    (hb : value b = 1) (res : DivResult) :
    Allowed a b .Floor res ↔ ∃ d, res = .Ok d ∧ value d = 0 := by
  have hr : RequiredValue .Floor (value a / value b) 0 := by
    show (0 : ℚ) = (⌊value a / value b⌋ : ℚ)
    rw [ha, hb, show ⌊(1 - 10 ^ (-39 : ℤ) : ℚ) / 1⌋ = 0 by rw [Int.floor_eq_iff]; norm_num]
    norm_num
  exact check_nonExact a b _ res 0 (by rw [hb]; norm_num) hr
    storable_zero

/-- Ceil(1 + 10^−39, 1) = 2. -/
theorem check_ceil_just_above_one (a b : Decimal) (ha : value a = 1 + 10 ^ (-39 : ℤ))
    (hb : value b = 1) (res : DivResult) :
    Allowed a b .Ceil res ↔ ∃ d, res = .Ok d ∧ value d = 2 := by
  have hr : RequiredValue .Ceil (value a / value b) 2 := by
    show (2 : ℚ) = (⌈value a / value b⌉ : ℚ)
    rw [ha, hb, show ⌈(1 + 10 ^ (-39 : ℤ) : ℚ) / 1⌉ = 2 by rw [Int.ceil_eq_iff]; norm_num]
    norm_num
  exact check_nonExact a b _ res 2 (by rw [hb]; norm_num) hr
    (by exact_mod_cast storable_int 2 (by norm_num))

/-- The inputs of the two checks above exist as stored numbers. -/
theorem exists_just_below_one : ∃ a : Decimal, value a = 1 - 10 ^ (-39 : ℤ) :=
  ⟨mkDecimal (10 ^ 39 - 1) (by norm_num) (-39) (by norm_num) false, by
    rw [value_mkDecimal]; norm_num⟩

theorem exists_just_above_one : ∃ a : Decimal, value a = 1 + 10 ^ (-39 : ℤ) :=
  ⟨mkDecimal (10 ^ 39 + 1) (by norm_num) (-39) (by norm_num) false, by
    rw [value_mkDecimal]; norm_num⟩

/-- A quotient that fits 256 bits only after trailing-zero removal:
`((2^256 − 1) × 10) / 0.1 = (2^256 − 1) × 100`. As an integer (exponent 0) its coefficient is
≥ 2^256, but `(2^256 − 1) × 10^2` is storable. -/
def bigQ : ℚ := (2 ^ 256 - 1) * 100

theorem bigQ_integer_coefficient_too_wide : (2 : ℚ) ^ 256 ≤ bigQ := by
  unfold bigQ; norm_num

theorem bigQ_storable : Storable bigQ :=
  storable_of _ (2 ^ 256 - 1) (by norm_num) 2 (by norm_num) (by unfold bigQ; norm_num)

theorem exists_big_dividend : ∃ a : Decimal, value a = (2 ^ 256 - 1) * 10 :=
  ⟨mkDecimal (2 ^ 256 - 1) (by norm_num) 1 (by norm_num) false, by
    rw [value_mkDecimal]; norm_num⟩

theorem exists_tenth : ∃ b : Decimal, value b = 1 / 10 :=
  ⟨mkDecimal 1 (by norm_num) (-1) (by norm_num) false, by rw [value_mkDecimal]; norm_num⟩

theorem bigQ_quotient (a b : Decimal) (ha : value a = (2 ^ 256 - 1) * 10) (hb : value b = 1 / 10) :
    value a / value b = bigQ := by
  rw [ha, hb]; unfold bigQ; norm_num

/-- `Floor` (and the same for every non-`Exact` kind with an integer quotient): `Ok` with value
`bigQ`. -/
theorem check_big_floor (a b : Decimal) (ha : value a = (2 ^ 256 - 1) * 10)
    (hb : value b = 1 / 10) (res : DivResult) :
    Allowed a b .Floor res ↔ ∃ d, res = .Ok d ∧ value d = bigQ := by
  have hr : RequiredValue .Floor (value a / value b) bigQ := by
    show bigQ = (⌊value a / value b⌋ : ℚ)
    rw [bigQ_quotient a b ha hb]
    unfold bigQ
    rw [show ((2 : ℚ) ^ 256 - 1) * 100 = (((2 ^ 256 - 1) * 100 : ℤ) : ℚ) by push_cast; ring,
      Int.floor_intCast]
  exact check_nonExact a b _ res bigQ (by rw [hb]; norm_num) hr
    bigQ_storable

/-- The exact quotient fits after removing trailing zeroes. -/
theorem check_big_exact (a b : Decimal) (ha : value a = (2 ^ 256 - 1) * 10)
    (hb : value b = 1 / 10) (res : DivResult) :
    Allowed a b .Exact res ↔ ∃ d, res = .Ok d ∧ value d = bigQ := by
  refine allowed_iff_ok a b .Exact res bigQ (by rw [hb]; norm_num) ?_ bigQ_storable
  rw [bigQ_quotient a b ha hb]
  exact ⟨⟨2 ^ 256 - 1, 2, by unfold bigQ; norm_num⟩, rfl⟩

/-! ## 9. Forbidden implementations do not satisfy the target -/

/-- An implementation that always fails with `Unrepresentable` is rejected (1/8 must succeed). -/
theorem always_unrepresentable_rejected :
    ¬ TargetFor (fun _ _ _ => Result.ok (.Err .Unrepresentable)) := by
  intro h
  obtain ⟨a, ha⟩ : ∃ a : Decimal, value a = 1 :=
    ⟨mkDecimal 1 (by norm_num) 0 (by norm_num) false, by rw [value_mkDecimal]; norm_num⟩
  obtain ⟨b, hb⟩ : ∃ b : Decimal, value b = 8 :=
    ⟨mkDecimal 8 (by norm_num) 0 (by norm_num) false, by rw [value_mkDecimal]; norm_num⟩
  obtain ⟨res, hres, _, hal⟩ := h a b .Exact trivial
  have hres := (Result.ok_injective hres).symm
  obtain ⟨d, hd, -⟩ := (check_one_eighth_exact a b ha hb _).1 (hal (by simp [RoundingOutOfRange]))
  rw [hres] at hd
  cases hd

theorem cohort_rejects_outer_failure (d : Decimal) :
    ¬ CohortTargetFor (fun _ _ _ => Result.fail .panic) := by
  intro h
  obtain ⟨_, _, run, _, _⟩ := h d d d d .Exact trivial rfl rfl
  exact Aeneas.Std.fail_not_ok run

end Feelite.DivisionSpecIndependent
