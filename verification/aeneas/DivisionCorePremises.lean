import DivisionSpec
import DecimalNormalForm
import SliceSearch
import DecimalPadding

namespace Feelite.DivisionCorePremises

open Aeneas Aeneas.Std
open Feelite.DivisionSpec (FixedExactDecimal coefficientValue decimalValue exactValue toFixed)
open feelite_decnum (Uint256)
open feelite_decnum.fixed_division (CompactDivisionError NonzeroDivisor)
open feelite_decnum.fixed_division.wide (QuantumQuotient)
open feelite_decnum.fixed_exact.normalized (ExactDecimal FixedExactError NarrowDecimal Normalization normalize)

def radix : Nat := 2 ^ 64
def capacity : Nat := 2 ^ 256

def wordsValue (words : List U64) : Nat :=
  words.foldr (fun word higher => word.val + radix * higher) 0

private theorem radix_pos : 0 < radix := by decide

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
    have hq : n / radix < radix ^ length :=
      (Nat.div_lt_iff_lt_mul radix_pos).2 (by simpa [pow_succ] using bound)
    change n % radix + radix * wordsValue (encodeWords length (n / radix)) = n
    rw [ih _ hq, Nat.mod_add_div]

theorem wordsValue_lt (words : List U64) : wordsValue words < radix ^ words.length := by
  induction words with
  | nil => decide
  | cons word words ih =>
    rw [List.length_cons, pow_succ, Nat.mul_comm (radix ^ words.length)]
    change word.val + radix * wordsValue words < radix * radix ^ words.length
    have wordFits : word.val < radix := U64.lt_succ_max word
    calc
      _ < radix + radix * wordsValue words := Nat.add_lt_add_right wordFits _
      _ = radix * (wordsValue words + 1) := by rw [Nat.mul_succ, Nat.add_comm radix]
      _ ≤ _ := Nat.mul_le_mul_left radix ih

def encode256 (n : Nat) : Uint256 :=
  Array.make 4#usize (encodeWords 4 n) (encodeWords_length 4 n)

theorem coefficientValue_encode256 {n : Nat} (fits : n < capacity) :
    coefficientValue (encode256 n) = n := wordsValue_encode 4 n fits

theorem coefficientValue_lt (n : Uint256) : coefficientValue n < capacity := by
  have bound := wordsValue_lt n.val
  rw [n.property] at bound
  exact bound

section Product

abbrev DivWordFn := Slice U64 → U64 → Result (U64 × Slice U64)
abbrev CombineFn := Slice U64 → Slice U64 → feelite_decnum.radix_carry.LimbOp → Result (Bool × Slice U64)
abbrev QuantumResult := core.result.Result (QuantumQuotient Uint256) CompactDivisionError
abbrev QuantumFn := Uint256 → NonzeroDivisor → I128 → I128 → Result QuantumResult
abbrev NormalizeResult := core.result.Result ExactDecimal FixedExactError
abbrev NormalizeFn (C : Type) := C → I128 → Bool → Result NormalizeResult
abbrev PaddingFn (C : Type) := C → U64 → Result (C × U32)

def ScalarPaddingPremise {C : Type} (magnitude : C → Nat) (f : PaddingFn C) : Prop :=
  ∀ a limit, ∃ reduced removed, f a limit = .ok (reduced, removed) ∧
    removed.val ≤ limit.val ∧ removed.val ≤ 77 ∧
    magnitude a = magnitude reduced * 10 ^ removed.val ∧
    (magnitude a = 0 → removed.val = 0) ∧
    (magnitude a ≠ 0 → removed.val < limit.val → magnitude reduced % 10 ≠ 0)

def DivWordPremise (f : DivWordFn) : Prop :=
  ∀ words divisor, words.val.length = 4 →
    (divisor.val = 2 ∨ divisor.val = 5) →
    ∃ r q, f words divisor = .ok (r, q) ∧ q.val.length = 4 ∧
      wordsValue words.val = wordsValue q.val * divisor.val + r.val ∧ r.val < divisor.val

abbrev PaddingPremise := DecimalPadding.RemovesZeros coefficientValue

def CombinePremise (f : CombineFn) : Prop :=
  ∀ left right, left.val.length = 4 → right.val.length = 4 →
    let a := wordsValue left.val
    let b := wordsValue right.val
    ∃ borrow low, f left right .Subtract = .ok (borrow, low) ∧ low.val.length = 4 ∧
      wordsValue low.val = (((a : Int) - b) % (capacity : Int)).toNat ∧ borrow = decide (a < b)

def InQuantumDomain (n d : Uint256) (delta quantum : Int) : Prop :=
  0 < coefficientValue n ∧ 0 < coefficientValue d ∧
    -(2 ^ 64 - 1) ≤ delta ∧ delta ≤ 2 ^ 64 - 1 ∧ -38 ≤ quantum ∧ quantum ≤ 0

def quotientPrefix (n d j : Nat) : Nat := n * 10 ^ j / d
def quotientRemainder (n d j : Nat) : Nat := n * 10 ^ j % d

private theorem hasStop (n d steps : Nat) :
    ∃ j, j = steps ∨ quotientRemainder n d j = 0 :=
  ⟨steps, Or.inl rfl⟩

structure QuantumFields where
  coefficient : Nat
  exponent : Int
  midpoint : Ordering
  inexact : Bool

noncomputable def quantumFields (n d : Nat) (delta quantum : Int) : Option QuantumFields :=
  if delta < quantum then
    let divisor := d * 10 ^ (quantum - delta).toNat
    let r := n % divisor
    some ⟨n / divisor, quantum, compare (2 * r) divisor, r != 0⟩
  else
    let steps := (delta - quantum).toNat
    let stop := Nat.find (hasStop n d steps)
    let r := quotientRemainder n d stop
    if quotientPrefix n d stop < capacity then
      some ⟨quotientPrefix n d stop, delta - (stop : Int), compare (2 * r) d, r != 0⟩
    else none

def QuantumResultMatches (expected : Option QuantumFields) (result : QuantumResult) : Prop :=
  match expected, result with
  | some fields, .Ok value =>
    coefficientValue value.coefficient = fields.coefficient ∧
    value.exponent.val = fields.exponent ∧ value.midpoint = fields.midpoint ∧
    value.inexact = fields.inexact
  | none, .Err .Unrepresentable => True
  | _, _ => False

def QuantumPremise (f : QuantumFn) : Prop :=
  ∀ n d delta quantum, InQuantumDomain n d delta.val quantum.val →
    ∃ result, f n d delta quantum = .ok result ∧
      QuantumResultMatches (quantumFields (coefficientValue n) (coefficientValue d)
        delta.val quantum.val) result

abbrev ScalarQuantumResult (C : Type) := core.result.Result (QuantumQuotient C) CompactDivisionError
abbrev ScalarQuantumFn (C : Type) := C → C → I128 → I128 → Result (ScalarQuantumResult C)

def InScalarQuantumDomain (width n d : Nat) (delta quantum : Int) : Prop :=
  0 < n ∧ 0 < d ∧
    -(2 ^ 64 - 1) ≤ delta ∧ delta ≤ 2 ^ 64 - 1 ∧ -38 ≤ quantum ∧ quantum ≤ 0 ∧
    delta - quantum ≤ 77 ∧
    n * 10 ^ (delta - quantum).toNat < 2 ^ width ∧ d < 2 ^ width

noncomputable def scalarQuantumFields (width n d : Nat) (delta quantum : Int) :
    Option QuantumFields :=
  (quantumFields n d delta quantum).filter (fun fields => decide (fields.coefficient < 2 ^ width))

def ScalarQuantumResultMatches {C : Type} (magnitude : C → Nat)
    (expected : Option QuantumFields) (result : ScalarQuantumResult C) : Prop :=
  match expected, result with
  | some fields, .Ok value =>
    value.exponent.val ≤ fields.exponent ∧
    magnitude value.coefficient = fields.coefficient * 10 ^ (fields.exponent - value.exponent.val).toNat ∧
    (fields.inexact = true → value.exponent.val = fields.exponent) ∧
    value.midpoint = fields.midpoint ∧ value.inexact = fields.inexact
  | none, .Err .Unrepresentable => True
  | _, _ => False

def ScalarQuantumPremise {C : Type} (width : Nat) (magnitude : C → Nat)
    (f : ScalarQuantumFn C) : Prop :=
  ∀ n d delta quantum, InScalarQuantumDomain width (magnitude n) (magnitude d) delta.val quantum.val →
    ∃ result, f n d delta quantum = .ok result ∧
      ScalarQuantumResultMatches magnitude
        (scalarQuantumFields width (magnitude n) (magnitude d) delta.val quantum.val) result

def InNormalizeDomain (exp : I128) : Prop :=
  (-(2 ^ 64 + 512) : Int) ≤ exp.val ∧ exp.val ≤ 2 ^ 64 + 512

def normalizeInputValue (magnitude : Nat) (exp : I128) (negative : Bool) : ℚ :=
  let n : Int := magnitude
  decimalValue (if negative then -n else n) exp.val

structure Canonical (stored : FixedExactDecimal) : Prop where
  zero : coefficientValue stored.coefficient = 0 →
    stored.exponent.val = 0 ∧ stored.negative = false
  reduced : coefficientValue stored.coefficient ≠ 0 →
    stored.exponent.val ≠ 2 ^ 63 - 1 →
    ¬ (10 : Nat) ∣ coefficientValue stored.coefficient

def NormalizeObservation (value : ℚ) (result : NormalizeResult) : Prop :=
  match result with
  | .Ok stored => exactValue (toFixed stored) = value ∧ Canonical (toFixed stored)
  | .Err .Unrepresentable => ¬ ∃ stored, exactValue stored = value

def WidthCanonical : NormalizeResult → Prop
  | .Ok (.Wide f) => 2 ^ 128 ≤ coefficientValue f.coefficient
  | _ => True

structure NormalizePremise {C : Type} (magnitude : C → Nat) (f : NormalizeFn C) : Prop where
  valueOrUnrepresentable : ∀ coefficient exp negative, InNormalizeDomain exp →
    ∃ result, f coefficient exp negative = .ok result ∧
      NormalizeObservation (normalizeInputValue (magnitude coefficient) exp negative) result
  widthCanonical : ∀ coefficient exp negative result, InNormalizeDomain exp →
    f coefficient exp negative = .ok result → WidthCanonical result

private theorem wordsValue_injective {left right : List U64}
    (lengths : left.length = right.length) (values : wordsValue left = wordsValue right) :
    left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp_all
  | cons a left ih =>
    cases right with
    | nil => simp at lengths
    | cons b right =>
      have ha : a.val < radix := U64.lt_succ_max a
      have hb : b.val < radix := U64.lt_succ_max b
      have low := congrArg (fun n => n % radix) values
      simp only [wordsValue, List.foldr_cons, Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.zero_mul,
        Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at low
      have same : a = b := (UScalar.eq_equiv a b).2 low
      subst b
      have tail : wordsValue left = wordsValue right := by
        simp only [wordsValue, List.foldr_cons] at values
        have products := Nat.add_left_cancel values
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < radix) products
      have lengths' : left.length = right.length := by simpa using lengths
      exact congrArg (List.cons a) (ih lengths' tail)

private def signedCoefficient (magnitude : Nat) (negative : Bool) : Int :=
  if negative then -(magnitude : Int) else (magnitude : Int)

private theorem decimalValue_eq (m e : Int) :
    decimalValue m e = (m : ℚ) * (10 : ℚ) ^ e := by
  by_cases h : m = 0 <;> simp [decimalValue, h]

private theorem exactValue_zero_iff (x : FixedExactDecimal) :
    exactValue x = 0 ↔ coefficientValue x.coefficient = 0 := by
  unfold exactValue
  rw [decimalValue_eq, mul_eq_zero]
  have h : (10 : ℚ) ^ x.exponent.val ≠ 0 := zpow_ne_zero _ (by decide)
  cases x.negative <;> simp [h]

private theorem signed_not_dvd {n : Nat} (negative : Bool) (h : ¬ (10 : Nat) ∣ n) :
    ¬ (10 : Int) ∣ signedCoefficient n negative := by
  have hs : ¬ (10 : Int) ∣ (n : Int) := by exact_mod_cast h
  cases negative <;> simpa [signedCoefficient] using hs

private theorem coefficientValue_injective {left right : Uint256}
    (values : coefficientValue left = coefficientValue right) : left = right := by
  apply Aeneas.Std.Array.ext
  exact wordsValue_injective (left.property.trans right.property.symm) values

private theorem signed_parts {left right : Nat} {negative negative' : Bool}
    (values : signedCoefficient left negative = signedCoefficient right negative')
    (zero : left = 0 → negative = false) (zero' : right = 0 → negative' = false) :
    left = right ∧ negative = negative' := by
  cases negative <;> cases negative' <;> simp_all [signedCoefficient]

/-- Equality of exact values determines all fields of canonical stored results.
Coefficients divisible by ten remain allowed at i64::MAX. -/
private theorem canonical_unique {left right : FixedExactDecimal}
    (canonical : Canonical left) (canonical' : Canonical right)
    (values : exactValue left = exactValue right) : left = right := by
  by_cases zero : coefficientValue left.coefficient = 0
  · have zero' : coefficientValue right.coefficient = 0 :=
      (exactValue_zero_iff right).1 (values.symm.trans ((exactValue_zero_iff left).2 zero))
    have coefficients := coefficientValue_injective (zero.trans zero'.symm)
    have exponents : left.exponent = right.exponent :=
      (IScalar.eq_equiv left.exponent right.exponent).2
        ((canonical.zero zero).1.trans (canonical'.zero zero').1.symm)
    have signs := (canonical.zero zero).2.trans (canonical'.zero zero').2.symm
    cases left
    cases right
    simp_all
  · have zero' : coefficientValue right.coefficient ≠ 0 := by
      intro hz
      apply zero
      exact (exactValue_zero_iff left).1 (values.trans ((exactValue_zero_iff right).2 hz))
    have rational :
        (signedCoefficient (coefficientValue left.coefficient) left.negative : ℚ)
            * (10 : ℚ) ^ left.exponent.val =
        (signedCoefficient (coefficientValue right.coefficient) right.negative : ℚ)
            * (10 : ℚ) ^ right.exponent.val := by
      simpa only [exactValue, signedCoefficient, decimalValue_eq] using values
    have left_bound : left.exponent.val < (2 ^ 63 : Int) := left.exponent.hBounds.2
    have right_bound : right.exponent.val < (2 ^ 63 : Int) := right.exponent.hBounds.2
    have exponents_value : left.exponent.val = right.exponent.val := by
      rcases lt_trichotomy left.exponent.val right.exponent.val with hlt | heq | hgt
      · have reduced := signed_not_dvd left.negative (canonical.reduced zero (by omega))
        exact (PublicClassificationSpecIndependent.normalForm_unique_le (Int.le_of_lt hlt) reduced rational).2
      · exact heq
      · have reduced := signed_not_dvd right.negative (canonical'.reduced zero' (by omega))
        exact (PublicClassificationSpecIndependent.normalForm_unique_le (Int.le_of_lt hgt) reduced rational.symm).2.symm
    rw [exponents_value] at rational
    have signed : signedCoefficient (coefficientValue left.coefficient) left.negative =
        signedCoefficient (coefficientValue right.coefficient) right.negative := by
      exact_mod_cast mul_right_cancel₀
        (zpow_ne_zero right.exponent.val (by decide : (10 : ℚ) ≠ 0)) rational
    obtain ⟨magnitudes, signs⟩ := signed_parts signed
      (fun hz => (canonical.zero hz).2) (fun hz => (canonical'.zero hz).2)
    have coefficients := coefficientValue_injective magnitudes
    have exponents := (IScalar.eq_equiv left.exponent right.exponent).2 exponents_value
    cases left
    cases right
    simp_all

private theorem narrow_magnitude (n : NarrowDecimal) :
    coefficientValue (toFixed (.Narrow n)).coefficient = n.coefficient.val := by
  have fits : n.coefficient.val < radix * radix := U128.lt_succ_max n.coefficient
  have high : n.coefficient.val / radix < radix :=
    (Nat.div_lt_iff_lt_mul radix_pos).2 fits
  change (n.coefficient.val % radix) % radix +
    radix * (n.coefficient.val / radix % radix + radix * (0 + radix * (0 + radix * 0))) =
      n.coefficient.val
  simp only [mul_zero, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt high, Nat.mod_add_div]

private theorem toFixed_injective_canonical {a b : ExactDecimal}
    (wa : WidthCanonical (.Ok a)) (wb : WidthCanonical (.Ok b))
    (same : toFixed a = toFixed b) : a = b := by
  cases a with
  | Narrow a =>
    cases b with
    | Narrow b =>
      have coeff := congrArg (fun d : FixedExactDecimal => coefficientValue d.coefficient) same
      rw [narrow_magnitude, narrow_magnitude] at coeff
      have c := (UScalar.eq_equiv a.coefficient b.coefficient).2 coeff
      have e := congrArg (fun d : FixedExactDecimal => d.exponent) same
      have n := congrArg (fun d : FixedExactDecimal => d.negative) same
      change a.exponent = b.exponent at e
      change a.negative = b.negative at n
      cases a
      cases b
      simp_all
    | Wide b =>
      have coeff := congrArg (fun d : FixedExactDecimal => coefficientValue d.coefficient) same
      rw [narrow_magnitude] at coeff
      exact ((not_le_of_gt (U128.lt_succ_max a.coefficient)) (coeff ▸ wb)).elim
  | Wide a =>
    cases b with
    | Narrow b =>
      have coeff := congrArg (fun d : FixedExactDecimal => coefficientValue d.coefficient) same.symm
      rw [narrow_magnitude] at coeff
      exact ((not_le_of_gt (U128.lt_succ_max b.coefficient)) (coeff ▸ wa)).elim
    | Wide b => exact congrArg ExactDecimal.Wide same

theorem NormalizePremise.result_eq_across {C C' : Type} {magnitude : C → Nat} {magnitude' : C' → Nat}
    {f : NormalizeFn C} {f' : NormalizeFn C'}
    (h : NormalizePremise magnitude f) (h' : NormalizePremise magnitude' f')
    {coefficient exp negative coefficient' exp' negative' result result'}
    (domain : InNormalizeDomain exp) (domain' : InNormalizeDomain exp')
    (value : normalizeInputValue (magnitude coefficient) exp negative =
      normalizeInputValue (magnitude' coefficient') exp' negative')
    (run : f coefficient exp negative = .ok result)
    (run' : f' coefficient' exp' negative' = .ok result') : result = result' := by
  have observe {C : Type} {m : C → Nat} {g : NormalizeFn C}
      (contract : NormalizePremise m g) {c e n r} (dom : InNormalizeDomain e)
      (returned : g c e n = .ok r) : NormalizeObservation (normalizeInputValue (m c) e n) r := by
    obtain ⟨out, call, correct⟩ := contract.valueOrUnrepresentable c e n dom
    exact Result.ok_injective (call.symm.trans returned) ▸ correct
  have obs := observe h domain run
  have obs' := observe h' domain' run'
  have width := h.widthCanonical _ _ _ _ domain run
  have width' := h'.widthCanonical _ _ _ _ domain' run'
  rw [← value] at obs'
  cases result with
  | Ok a =>
    cases result' with
    | Ok b =>
      exact congrArg core.result.Result.Ok (toFixed_injective_canonical width width'
        (canonical_unique obs.2 obs'.2 (obs.1.trans obs'.1.symm)))
    | Err error =>
      cases error
      exact False.elim (obs' ⟨toFixed a, obs.1⟩)
  | Err error =>
    cases error
    cases result' with
    | Ok b => exact False.elim (obs ⟨toFixed b, obs'.1⟩)
    | Err error' => cases error'; rfl

theorem NormalizePremise.result_eq_of_value_eq {C : Type} {magnitude : C → Nat} {f : NormalizeFn C}
    (h : NormalizePremise magnitude f)
    {coefficient exp negative coefficient' exp' negative' result result'} :
    InNormalizeDomain exp → InNormalizeDomain exp' →
    normalizeInputValue (magnitude coefficient) exp negative =
      normalizeInputValue (magnitude coefficient') exp' negative' →
    f coefficient exp negative = .ok result →
    f coefficient' exp' negative' = .ok result' → result = result' :=
  h.result_eq_across h

private def divWordModel : DivWordFn := fun words divisor =>
  if positive : 0 < divisor.val then
    let n := wordsValue words.val
    let quotient := encodeWords words.val.length (n / divisor.val)
    let remainder := U64.ofNatCore (n % divisor.val)
      (Nat.lt_trans (Nat.mod_lt _ positive) (U64.lt_succ_max divisor))
    .ok (remainder, Slice.from quotient (by
      rw [encodeWords_length]
      exact words.property))
  else .fail .divisionByZero

private theorem divWordModel_satisfies : DivWordPremise divWordModel := by
  intro words divisor width h
  have positive : 0 < divisor.val := by omega
  rw [divWordModel, dite_eq_left positive]
  refine ⟨_, _, rfl, ?_, ?_, Nat.mod_lt _ positive⟩
  · rw [Slice.from_val, encodeWords_length, width]
  · rw [Slice.from_val, wordsValue_encode]
    · let n := wordsValue words.val
      change n = n / divisor.val * divisor.val + n % divisor.val
      rw [Nat.mul_comm (_ / divisor.val) divisor.val, Nat.add_comm, Nat.mod_add_div]
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) (wordsValue_lt words.val)

private def combineModel : CombineFn := fun left right _ =>
  let a := wordsValue left.val
  let b := wordsValue right.val
  let n := (((a : Int) - b) % (capacity : Int)).toNat
  .ok (decide (a < b), Slice.from (encodeWords left.val.length n) (by
    rw [encodeWords_length]
    exact left.property))

private theorem combineModel_satisfies : CombinePremise combineModel := by
  intro left right hl _
  refine ⟨_, _, rfl, ?_, ?_, rfl⟩
  · rw [Slice.from_val, encodeWords_length, hl]
  · have pos : (0 : Int) < (capacity : Nat) := by decide
    have h := Int.emod_lt_of_pos ((wordsValue left.val : Int) - wordsValue right.val) pos
    rw [Slice.from_val, hl, wordsValue_encode]
    change (((wordsValue left.val : Int) - wordsValue right.val) % (capacity : Int)).toNat < capacity
    omega

private theorem quantumFields_bounded {n d : Nat} {delta quantum : Int} {fields : QuantumFields}
    (hn : n < capacity) (deltaLow : -(2 ^ 64 - 1) ≤ delta)
    (deltaHigh : delta ≤ 2 ^ 64 - 1) (quantumLow : -38 ≤ quantum)
    (quantumHigh : quantum ≤ 0)
    (computed : quantumFields n d delta quantum = some fields) :
    fields.coefficient < capacity ∧ -(2 ^ 127 : Int) ≤ fields.exponent ∧
      fields.exponent < (2 ^ 127 : Int) := by
  unfold quantumFields at computed
  split at computed
  · cases computed
    dsimp
    exact ⟨(Nat.div_le_self ..).trans_lt hn, by omega, by omega⟩
  · rename_i order
    dsimp only at computed
    let steps := (delta - quantum).toNat
    let stop := Nat.find (hasStop n d steps)
    have stop_le : stop ≤ steps := Nat.find_min' _ (Or.inl rfl)
    have stop_bound : (stop : Int) ≤ delta - quantum := by omega
    change (if quotientPrefix n d stop < capacity then _ else _) = some fields at computed
    split at computed
    · rename_i fits
      cases computed
      exact ⟨fits, by dsimp; omega, by dsimp; omega⟩
    · contradiction

private noncomputable def quantumModel : QuantumFn := fun n d delta quantum => by
  classical
  let expected := quantumFields (coefficientValue n) (coefficientValue d) delta.val quantum.val
  exact match expected with
  | none => .ok (.Err .Unrepresentable)
  | some fields =>
    if bound : -(2 ^ 127 : Int) ≤ fields.exponent ∧ fields.exponent < (2 ^ 127 : Int) then
      .ok (.Ok ⟨encode256 fields.coefficient, I128.ofIntCore fields.exponent bound,
        fields.midpoint, fields.inexact⟩)
    else .ok (.Err .Unrepresentable)

private theorem quantumModel_satisfies : QuantumPremise quantumModel := by
  intro n d delta quantum domain
  obtain ⟨_, _, dl, dh, ql, qh⟩ := domain
  cases computed : quantumFields (coefficientValue n) (coefficientValue d) delta.val quantum.val with
  | none =>
    refine ⟨.Err .Unrepresentable, ?_, trivial⟩
    simp only [quantumModel, computed]
  | some fields =>
    have bounds := quantumFields_bounded (coefficientValue_lt n) dl dh ql qh computed
    refine ⟨.Ok ⟨encode256 fields.coefficient, I128.ofIntCore fields.exponent bounds.2,
      fields.midpoint, fields.inexact⟩, ?_, ?_⟩
    · simp only [quantumModel, computed, dite_eq_left bounds.2]
    · exact ⟨coefficientValue_encode256 bounds.1, I128.ofInt_val_eq bounds.2, rfl, rfl⟩

private noncomputable def scalarQuantumModel {C : Type} (width : Nat) (magnitude : C → Nat)
    (encode : Nat → C) : ScalarQuantumFn C := fun n d delta quantum =>
  match scalarQuantumFields width (magnitude n) (magnitude d) delta.val quantum.val with
  | none => .ok (.Err .Unrepresentable)
  | some fields =>
    if bound : -(2 ^ 127 : Int) ≤ fields.exponent ∧ fields.exponent < (2 ^ 127 : Int) then
      .ok (.Ok ⟨encode fields.coefficient, I128.ofIntCore fields.exponent bound, fields.midpoint,
        fields.inexact⟩)
    else .ok (.Err .Unrepresentable)

private theorem scalarQuantumModel_satisfies {C : Type} {width : Nat} {magnitude : C → Nat}
    {encode : Nat → C} (wide : 2 ^ width ≤ capacity)
    (encoded : ∀ n, n < 2 ^ width → magnitude (encode n) = n) :
    ScalarQuantumPremise width magnitude (scalarQuantumModel width magnitude encode) := by
  intro n d delta quantum domain
  obtain ⟨_, _, dl, dh, ql, qh, _, scaled, _⟩ := domain
  have hn := (Nat.le_mul_of_pos_right (magnitude n) (Nat.pow_pos (by decide))).trans_lt
    (scaled.trans_le wide)
  unfold scalarQuantumModel
  cases computed : quantumFields (magnitude n) (magnitude d) delta.val quantum.val with
  | none =>
    exact ⟨.Err .Unrepresentable, by simp [scalarQuantumFields, computed], by
      simp [scalarQuantumFields, computed, ScalarQuantumResultMatches]⟩
  | some fields =>
    by_cases fits : fields.coefficient < 2 ^ width
    · have bounds := (quantumFields_bounded hn dl dh ql qh computed).2
      refine ⟨.Ok ⟨encode fields.coefficient, I128.ofIntCore fields.exponent bounds,
        fields.midpoint, fields.inexact⟩, ?_, ?_⟩
      · simp only [scalarQuantumFields, Option.filter, computed, fits, decide_true, ite_true,
          dite_eq_left bounds]
      · simp [scalarQuantumFields, Option.filter, computed, fits, ScalarQuantumResultMatches,
          I128.ofInt_val_eq, encoded _ fits]
    · exact ⟨.Err .Unrepresentable, by simp [scalarQuantumFields, Option.filter, computed, fits], by
        simp [scalarQuantumFields, Option.filter, computed, fits, ScalarQuantumResultMatches]⟩

private theorem canonical_exists (d : FixedExactDecimal) :
    ∃ canonical, exactValue canonical = exactValue d ∧ Canonical canonical := by
  generalize h : coefficientValue d.coefficient = n
  induction n using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    by_cases zero : n = 0
    · refine ⟨⟨encode256 0, 0#i64, false⟩, ?_, ?_⟩
      · simp [exactValue, h, zero, coefficientValue_encode256 (by decide : 0 < capacity),
          decimalValue]
      · constructor
        · intro _
          exact ⟨rfl, rfl⟩
        · intro hn
          exact (hn (coefficientValue_encode256 (by decide : 0 < capacity))).elim
    by_cases atMax : d.exponent.val = 2 ^ 63 - 1
    · exact ⟨d, rfl, ⟨fun hz => (zero (h.symm.trans hz)).elim, fun _ he => (he atMax).elim⟩⟩
    by_cases divisible : 10 ∣ n
    · have smaller : n / 10 < n := Nat.div_lt_self (Nat.pos_of_ne_zero zero) (by decide)
      have hn := coefficientValue_lt d.coefficient
      rw [h] at hn
      have bounds := d.exponent.hBounds
      have nextBounds : -(2 ^ 63 : Int) ≤ d.exponent.val + 1 ∧
          d.exponent.val + 1 < 2 ^ 63 := by
        change -(2 ^ 63 : Int) ≤ d.exponent.val ∧ d.exponent.val < 2 ^ 63 at bounds
        omega
      let next : FixedExactDecimal :=
        ⟨encode256 (n / 10), I64.ofIntCore _ nextBounds, d.negative⟩
      have valNext : coefficientValue next.coefficient = n / 10 :=
        coefficientValue_encode256 (smaller.trans hn)
      obtain ⟨r, hr, form⟩ := ih (n / 10) smaller next valNext
      refine ⟨r, hr.trans ?_, form⟩
      have ten := Nat.div_mul_cancel divisible
      have coeff : ((n : Nat) : ℚ) = ((n / 10 : Nat) : ℚ) * 10 := by
        exact_mod_cast ten.symm
      have decimal_eq (m e : Int) : decimalValue m e = (m : ℚ) * (10 : ℚ) ^ e := by
        by_cases h : m = 0 <;> simp [decimalValue, h]
      simp only [exactValue, valNext, h, next, I64.ofInt_val_eq, decimal_eq]
      cases d.negative <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, Int.cast_neg, Int.cast_natCast,
          zpow_add₀ (by decide : (10 : ℚ) ≠ 0), zpow_one, coeff] <;> ring
    · exact ⟨d, rfl, ⟨fun hz => (zero (h.symm.trans hz)).elim, fun _ _ => h ▸ divisible⟩⟩

private def widthCanonicalModel (stored : FixedExactDecimal) : ExactDecimal :=
  if fits : coefficientValue stored.coefficient < 2 ^ 128 then
    .Narrow ⟨U128.ofNatCore _ fits, stored.exponent, stored.negative⟩
  else .Wide stored

private theorem widthCanonicalModel_fixed (stored : FixedExactDecimal) :
    toFixed (widthCanonicalModel stored) = stored := by
  unfold widthCanonicalModel
  split
  · rename_i fits
    have equal : (toFixed (.Narrow ⟨U128.ofNatCore _ fits, stored.exponent, stored.negative⟩)).coefficient =
        stored.coefficient := by
      apply Aeneas.Std.Array.ext
      apply wordsValue_injective
      · exact (toFixed (.Narrow ⟨U128.ofNatCore _ fits, stored.exponent, stored.negative⟩)).coefficient.property.trans stored.coefficient.property.symm
      · change coefficientValue (toFixed (.Narrow ⟨U128.ofNatCore _ fits, stored.exponent, stored.negative⟩)).coefficient =
          coefficientValue stored.coefficient
        rw [narrow_magnitude, U128.ofNatCore_val_eq]
    cases stored
    simp_all [toFixed]
  · rfl

private noncomputable def normalizeValueModel (value : ℚ) : NormalizeResult := by
  classical
  exact if h : ∃ stored, exactValue stored = value ∧ Canonical stored
    then .Ok (widthCanonicalModel (Classical.choose h)) else .Err .Unrepresentable

private noncomputable def normalizeModel {C : Type} (magnitude : C → Nat) : NormalizeFn C :=
  fun coefficient exp negative => .ok (normalizeValueModel
    (normalizeInputValue (magnitude coefficient) exp negative))

private theorem normalizeModel_satisfies {C : Type} (magnitude : C → Nat) :
    NormalizePremise magnitude (normalizeModel magnitude) := by
  classical
  constructor
  · intro coefficient exp negative _
    refine ⟨_, rfl, ?_⟩
    let value := normalizeInputValue (magnitude coefficient) exp negative
    change NormalizeObservation value (normalizeValueModel value)
    unfold normalizeValueModel
    split
    · change exactValue (toFixed (widthCanonicalModel _)) = value ∧
        Canonical (toFixed (widthCanonicalModel _))
      rw [widthCanonicalModel_fixed]
      exact Classical.choose_spec ‹∃ stored, exactValue stored = value ∧ Canonical stored›
    · rintro ⟨d, hd⟩
      obtain ⟨r, hr, form⟩ := canonical_exists d
      exact ‹¬ ∃ stored, exactValue stored = value ∧ Canonical stored› ⟨r, hr.trans hd, form⟩
  · intro coefficient exp negative result _ returned
    rw [← Result.ok_injective returned]
    unfold normalizeValueModel
    split
    · unfold widthCanonicalModel
      split
      · trivial
      · exact le_of_not_gt ‹¬ _›
    · trivial

private noncomputable def scalarPaddingModel {C : Type}
    (magnitude : C → Nat) (encode : Nat → C) : PaddingFn C := fun a limit => do
  let (reduced, removed) ← DecimalPadding.model coefficientValue encode256 (encode256 (magnitude a)) limit
  .ok (encode (coefficientValue reduced), removed)

private theorem scalarPaddingModel_satisfies {C : Type} {magnitude : C → Nat} {encode : Nat → C}
    {bound : Nat} (fits : ∀ a, magnitude a < bound) (wide : bound ≤ capacity)
    (encoded : ∀ n, n < bound → magnitude (encode n) = n) :
    ScalarPaddingPremise magnitude (scalarPaddingModel magnitude encode) := by
  intro a limit
  obtain ⟨reduced, removed, run, lim, cap, value, zero, complete⟩ :=
    DecimalPadding.model_removesZeros coefficientValue encode256 coefficientValue_lt
      (fun _ => coefficientValue_encode256) (encode256 (magnitude a)) limit
  rw [coefficientValue_encode256 ((fits a).trans_le wide)] at value zero complete
  have reducedFits : coefficientValue reduced < bound := by
    have le : coefficientValue reduced ≤ magnitude a := by
      rw [value]
      exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    exact le.trans_lt (fits a)
  refine ⟨encode (coefficientValue reduced), removed, ?_, lim, cap, ?_, zero, ?_⟩
  · rw [scalarPaddingModel, run, Std.bind_ok]
    rfl
  · rw [encoded _ reducedFits]
    exact value
  · rw [encoded _ reducedFits]
    exact complete

end Product

section StandardLibrary

abbrev WordIter := core.slice.iter.Iter U64
abbrev RevWordIter := core.iter.adapters.rev.Rev WordIter

def bitWidth (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

def cmpRevWords : RevWordIter → RevWordIter → Result Ordering := fun ⟨left⟩ ⟨right⟩ =>
  .ok (compare (wordsValue left.slice.val) (wordsValue right.slice.val))

def mapOrModel : Option Usize → Result Usize
  | none => .ok 0#usize
  | some index => index + 1#usize

def branchModel (value : Option Uint256) :
    Result (core.ops.control_flow.ControlFlow (Option Never) Uint256) :=
  .ok (match value with | none => .Break none | some x => .Continue x)

def rPositionModel (it : WordIter) : Result (Option Usize × WordIter) :=
  Feelite.SliceSearch.nonzeroFromBack it.slice.val.length it

def TrailingZeros (width x z : Nat) : Prop :=
  (x = 0 → z = width) ∧
  (x ≠ 0 → 2 ^ z ∣ x ∧ ∀ k, 2 ^ k ∣ x → k ≤ z)

private noncomputable def trailingCount (width x : Nat) : Nat := by
  classical
  exact if x = 0 then width else Nat.findGreatest (fun k => 2 ^ k ∣ x) width

private theorem trailingCount_le (width x : Nat) : trailingCount width x ≤ width := by
  classical
  unfold trailingCount
  split
  · exact le_rfl
  · exact Nat.findGreatest_le _

private noncomputable def trailingModel (width x : Nat) (h : width < 2 ^ 32) : Result U32 :=
  .ok (U32.ofNatCore (trailingCount width x) ((trailingCount_le width x).trans_lt h))

private theorem trailingModel_correct {width x : Nat} (fits : x < 2 ^ width)
    (h : width < 2 ^ 32) :
    ∃ z, trailingModel width x h = .ok z ∧ TrailingZeros width x z.val := by
  classical
  refine ⟨_, rfl, ?_⟩
  change TrailingZeros width x (trailingCount width x)
  constructor
  · intro zero
    simp [trailingCount, zero]
  · intro nonzero
    simp only [trailingCount, ite_eq_right nonzero]
    refine ⟨Nat.findGreatest_spec (P := fun k => 2 ^ k ∣ x) (Nat.zero_le _) (by simp), ?_⟩
    intro k divides
    have bound : k ≤ width := by
      by_contra! large
      exact (not_le_of_gt fits) ((Nat.pow_le_pow_right (by decide) large.le).trans
        (Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) divides))
    exact Nat.le_findGreatest (P := fun k => 2 ^ k ∣ x) bound divides

private def fromU32Model (x : U32) : Result I128 :=
  .ok (I128.ofIntCore x.val (by
    have hx := U32.lt_succ_max x
    change x.val < 4294967296 at hx
    change -(2 ^ 127 : Int) ≤ (x.val : Int) ∧ (x.val : Int) < 2 ^ 127
    omega))

private def fromU8Model (x : U8) : Result I32 :=
  .ok (I32.ofIntCore x.val (by
    have hx := U8.lt_succ_max x
    change x.val < 256 at hx
    change -(2 ^ 31 : Int) ≤ (x.val : Int) ∧ (x.val : Int) < 2 ^ 31
    omega))

private theorem mulAddBound (x factor carry : U64) :
    x.val * factor.val + carry.val < radix * radix := by
  have hx := U64.lt_succ_max x
  have hf := U64.lt_succ_max factor
  have hc := U64.lt_succ_max carry
  change x.val < 18446744073709551616 at hx
  change factor.val < 18446744073709551616 at hf
  change carry.val < 18446744073709551616 at hc
  have hmul : x.val * factor.val ≤ 18446744073709551615 * 18446744073709551615 :=
    Nat.mul_le_mul (by omega) (by omega)
  change x.val * factor.val + carry.val < 18446744073709551616 * 18446744073709551616
  omega

private def carryingMulAddModel (x factor carry _ : U64) : Result (U64 × U64) :=
  let n := x.val * factor.val + carry.val
  .ok (U64.ofNatCore (n % radix) (Nat.mod_lt _ radix_pos),
    U64.ofNatCore (n / radix) ((Nat.div_lt_iff_lt_mul radix_pos).2 (mulAddBound x factor carry)))

private def powModel (base : U64) (exp : U32) : Result U64 :=
  if h : base.val ^ exp.val < radix then .ok (U64.ofNatCore (base.val ^ exp.val) h)
  else .fail .integerOverflow

private noncomputable def extractedIterCmp : RevWordIter → RevWordIter → Result Ordering :=
  let revInst := feelite_decnum.core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator
    (feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U64)
  feelite_decnum.core.iter.traits.iterator.Iterator.cmp.default revInst
    (core.iter.traits.collect.IntoIterator.Blanket revInst)
    (feelite_decnum.Shared0A.Insts.CoreCmpOrd core.cmp.OrdU64)

private noncomputable def extractedMapOr (index : Option Usize) : Result Usize :=
  feelite_decnum.core.option.Option.map_or
    feelite_decnum.payload.integer_words.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize
    index 0#usize ()

private noncomputable def extractedRPosition (it : WordIter) : Result (Option Usize × WordIter) :=
  feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition
    feelite_decnum.payload.integer_words.closure.Insts.CoreOpsFunctionFnMutTupleShared1U64Bool
    (feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT U64)
    (feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U64)
    it ()

end StandardLibrary

structure Dependencies where
  fromU32 : U32 → Result I128
  fromU8 : U8 → Result I32
  carryingMulAdd : U64 → U64 → U64 → U64 → Result (U64 × U64)
  pow : U64 → U32 → Result U64
  bitWidth64 : U64 → Result U32
  trailingZeros64 : U64 → Result U32
  trailingZeros128 : U128 → Result U32
  wrappingPow64 : U64 → U32 → Result U64
  wrappingPow128 : U128 → U32 → Result U128
  refCmp : U64 → U64 → Result Ordering
  iterCmp : RevWordIter → RevWordIter → Result Ordering
  mapOr : Option Usize → Result Usize
  rPosition : WordIter → Result (Option Usize × WordIter)
  branch : Option Uint256 → Result (core.ops.control_flow.ControlFlow (Option Never) Uint256)
  fromResidual : Option Never → Result (Option Uint256)
  divWord : DivWordFn
  padding64 : PaddingFn U64
  padding128 : PaddingFn U128
  padding : DecimalPadding.RemoveFn
  combine : CombineFn
  quantum64 : ScalarQuantumFn U64
  quantum128 : ScalarQuantumFn U128
  quantum : QuantumFn
  normalize64 : NormalizeFn U64
  normalize128 : NormalizeFn U128
  normalize : NormalizeFn Uint256

def RPositionPremise (search : WordIter → Result (Option Usize × WordIter)) : Prop :=
  ∀ it, it.i = 0 → (it.slice.val.length = 4 ∨ it.slice.val.length = 8) →
    ∀ i rest₀, rPositionModel it = .ok (i, rest₀) → ∃ rest, search it = .ok (i, rest)

def ExponentCast {Error : Type}
    (cast : I128 → Result (core.result.Result I64 Error)) : Prop :=
  ∀ e : I128,
    (DivisionSpec.FitsI64 e.val → ∃ x, cast e = .ok (.Ok x) ∧ x.val = e.val) ∧
    (¬ DivisionSpec.FitsI64 e.val → ∃ err, cast e = .ok (.Err err))

structure StandardLibraryContracts (d : Dependencies) : Prop where
  fromU32 : ∀ x, ∃ y, d.fromU32 x = .ok y ∧ y.val = (x.val : Int)
  fromU8 : ∀ x, ∃ y, d.fromU8 x = .ok y ∧ y.val = (x.val : Int)
  carryingMulAdd : ∀ x factor carry, ∃ low high, d.carryingMulAdd x factor carry 0#u64 =
    .ok (low, high) ∧ low.val + high.val * radix = x.val * factor.val + carry.val
  pow : ∀ base exp, base.val ^ exp.val < radix →
    ∃ y, d.pow base exp = .ok y ∧ y.val = base.val ^ exp.val
  bitWidth64 : ∀ x : U64, ∃ b, d.bitWidth64 x = .ok b ∧
    b.val = if x.val = 0 then 0 else Nat.log 2 x.val + 1
  trailingZeros64 : ∀ x, ∃ z, d.trailingZeros64 x = .ok z ∧ TrailingZeros 64 x.val z.val
  trailingZeros128 : ∀ x, ∃ z, d.trailingZeros128 x = .ok z ∧ TrailingZeros 128 x.val z.val
  wrappingPow64 : ∀ x n, ∃ y, d.wrappingPow64 x n = .ok y ∧ y.val = x.val ^ n.val % 2 ^ 64
  wrappingPow128 : ∀ x n, ∃ y, d.wrappingPow128 x n = .ok y ∧ y.val = x.val ^ n.val % 2 ^ 128
  refCmp : ∀ a b, d.refCmp a b = core.cmp.OrdU64.cmp a b
  iterCmp : ∀ (a b : WordIter), a.i = 0 → b.i = 0 →
    a.slice.val.length = 4 → b.slice.val.length = 4 →
    d.iterCmp ⟨a⟩ ⟨b⟩ = cmpRevWords ⟨a⟩ ⟨b⟩
  mapOr : d.mapOr none = .ok 0#usize ∧ ∀ i, i.val < 8 → d.mapOr (some i) = mapOrModel (some i)
  rPosition : RPositionPremise d.rPosition
  branch : ∀ value, d.branch value = branchModel value
  fromResidual : d.fromResidual none = .ok none

structure ProductContracts (d : Dependencies) : Prop where
  divWord : DivWordPremise d.divWord
  padding64 : ScalarPaddingPremise (fun n => n.val) d.padding64
  padding128 : ScalarPaddingPremise (fun n => n.val) d.padding128
  padding : PaddingPremise d.padding
  combine : CombinePremise d.combine
  quantum64 : ScalarQuantumPremise 64 (fun n => n.val) d.quantum64
  quantum128 : ScalarQuantumPremise 128 (fun n => n.val) d.quantum128
  quantum : QuantumPremise d.quantum
  normalize64 : NormalizePremise (fun n => n.val) d.normalize64
  normalize128 : NormalizePremise (fun n => n.val) d.normalize128
  normalize : NormalizePremise coefficientValue d.normalize

def ContractsFor (d : Dependencies) : Prop := StandardLibraryContracts d ∧ ProductContracts d

noncomputable def extracted : Dependencies where
  fromU32 := feelite_decnum.I128.Insts.CoreConvertFromU32.from
  fromU8 := feelite_decnum.I32.Insts.CoreConvertFromU8.from
  carryingMulAdd := feelite_decnum.core.num.U64.carrying_mul_add
  pow := feelite_decnum.core.num.U64.pow
  bitWidth64 := feelite_decnum.core.num.U64.bit_width
  trailingZeros64 := feelite_decnum.core.num.U64.trailing_zeros
  trailingZeros128 := feelite_decnum.core.num.U128.trailing_zeros
  wrappingPow64 := feelite_decnum.core.num.U64.wrapping_pow
  wrappingPow128 := feelite_decnum.core.num.U128.wrapping_pow
  refCmp := feelite_decnum.Shared0A.Insts.CoreCmpOrd.cmp core.cmp.OrdU64
  iterCmp := extractedIterCmp
  mapOr := extractedMapOr
  rPosition := extractedRPosition
  branch := feelite_decnum.core.option.Option.Insts.CoreOpsTry_traitTry.branch
  fromResidual := feelite_decnum.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual Uint256
  divWord := feelite_decnum.div_word.div_word_in_place
  padding64 := feelite_decnum.U64.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.strip_padding
  padding128 := feelite_decnum.U128.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.strip_padding
  padding := feelite_decnum.Uint256.Insts.Feelite_decnumFixed_exactNormalizedCoefficient.strip_padding
  combine := feelite_decnum.radix_carry.combine_equal_width.byOp
  quantum64 := feelite_decnum.fixed_division.wide.quantum_quotient
    feelite_decnum.U64.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient
  quantum128 := feelite_decnum.fixed_division.wide.quantum_quotient
    feelite_decnum.U128.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient
  quantum := feelite_decnum.fixed_division.wide.quantum_quotient
    Uint256.Insts.Feelite_decnumFixed_divisionWideDivisionCoefficient
  normalize64 := normalize feelite_decnum.U64.Insts.Feelite_decnumFixed_exactNormalizedNormalization
  normalize128 := normalize feelite_decnum.U128.Insts.Feelite_decnumFixed_exactNormalizedNormalization
  normalize := normalize feelite_decnum.Uint256.Insts.Feelite_decnumFixed_exactNormalizedNormalization

abbrev Contracts := ContractsFor extracted

private noncomputable def model : Dependencies where
  fromU32 := fromU32Model
  fromU8 := fromU8Model
  carryingMulAdd := carryingMulAddModel
  pow := powModel
  bitWidth64 := fun x => .ok ⟨BitVec.ofNat 32 (if x.val = 0 then 0 else Nat.log 2 x.val + 1)⟩
  trailingZeros64 := fun x => trailingModel 64 x.val (by decide)
  trailingZeros128 := fun x => trailingModel 128 x.val (by decide)
  wrappingPow64 := fun x n => .ok ⟨BitVec.ofNat 64 (x.val ^ n.val)⟩
  wrappingPow128 := fun x n => .ok ⟨BitVec.ofNat 128 (x.val ^ n.val)⟩
  refCmp := core.cmp.OrdU64.cmp
  iterCmp := cmpRevWords
  mapOr := mapOrModel
  rPosition := rPositionModel
  branch := branchModel
  fromResidual := fun _ => .ok none
  divWord := divWordModel
  padding64 := scalarPaddingModel (fun n : U64 => n.val) (fun n => ⟨BitVec.ofNat 64 n⟩)
  padding128 := scalarPaddingModel (fun n : U128 => n.val) (fun n => ⟨BitVec.ofNat 128 n⟩)
  padding := DecimalPadding.model coefficientValue encode256
  combine := combineModel
  quantum64 := scalarQuantumModel 64 (fun n : U64 => n.val) (fun n => ⟨BitVec.ofNat 64 n⟩)
  quantum128 := scalarQuantumModel 128 (fun n : U128 => n.val) (fun n => ⟨BitVec.ofNat 128 n⟩)
  quantum := quantumModel
  normalize64 := normalizeModel (fun n : U64 => n.val)
  normalize128 := normalizeModel (fun n : U128 => n.val)
  normalize := normalizeModel coefficientValue

theorem premisesJointlySatisfiable : ∃ d, ContractsFor d := by
  refine ⟨model, ⟨?_, ?_⟩⟩
  swap
  · exact ⟨divWordModel_satisfies,
      scalarPaddingModel_satisfies (encode := fun n => (⟨BitVec.ofNat 64 n⟩ : U64)) U64.lt_succ_max (by decide) (fun n h =>
        Nat.mod_eq_of_lt h),
      scalarPaddingModel_satisfies (encode := fun n => (⟨BitVec.ofNat 128 n⟩ : U128)) U128.lt_succ_max (by decide) (fun n h =>
        Nat.mod_eq_of_lt h),
      DecimalPadding.model_removesZeros _ _ coefficientValue_lt fun _ => coefficientValue_encode256,
      combineModel_satisfies,
      scalarQuantumModel_satisfies (width := 64) (magnitude := fun n : U64 => n.val)
        (encode := fun n => ⟨BitVec.ofNat 64 n⟩) (by decide) (fun _ h => Nat.mod_eq_of_lt h),
      scalarQuantumModel_satisfies (width := 128) (magnitude := fun n : U128 => n.val)
        (encode := fun n => ⟨BitVec.ofNat 128 n⟩) (by decide) (fun _ h => Nat.mod_eq_of_lt h),
      quantumModel_satisfies, normalizeModel_satisfies _,
      normalizeModel_satisfies _, normalizeModel_satisfies _⟩
  constructor
  · intro x
    exact ⟨_, rfl, I128.ofInt_val_eq _⟩
  · intro x
    exact ⟨_, rfl, I32.ofInt_val_eq _⟩
  · intro x factor carry
    refine ⟨_, _, rfl, ?_⟩
    let n := x.val * factor.val + carry.val
    change n % radix + n / radix * radix = n
    rw [Nat.mul_comm (_ / radix) radix, Nat.mod_add_div]
  · intro base exp h
    change ∃ y, powModel base exp = .ok y ∧ _
    rw [powModel, dite_eq_left h]
    exact ⟨_, rfl, U64.ofNatCore_val_eq _⟩
  · intro x
    refine ⟨_, rfl, Nat.mod_eq_of_lt ?_⟩
    split
    · decide
    · have h := Nat.log_lt_of_lt_pow ‹x.val ≠ 0›
        (show x.val < 2 ^ 64 from U64.lt_succ_max x)
      omega
  · exact fun x => trailingModel_correct (U64.lt_succ_max x) (by decide)
  · exact fun x => trailingModel_correct (U128.lt_succ_max x) (by decide)
  · exact fun _ _ => ⟨_, rfl, rfl⟩
  · exact fun _ _ => ⟨_, rfl, rfl⟩
  · exact fun _ _ => rfl
  · exact fun _ _ _ _ _ _ => rfl
  · exact ⟨rfl, fun _ _ => rfl⟩
  · exact fun _ _ _ _ rest h => ⟨rest, h⟩
  · exact fun _ => rfl
  · rfl

#print axioms premisesJointlySatisfiable
#print axioms Contracts

end Feelite.DivisionCorePremises
