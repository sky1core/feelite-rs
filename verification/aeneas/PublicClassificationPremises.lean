import PublicClassificationSpec
import PublicClassificationSpecIndependent
import Mathlib.Data.Nat.Digits.Lemmas

namespace Feelite.PublicClassificationPremises

open Aeneas.Std
open Feelite.PublicClassificationSpec (coefficientValue)
open feelite.feelite_decnum (Uint256)

section StandardLibrary

abbrev ByteIter := core.slice.iter.Iter U8
abbrev AnyFn :=
  ∀ {P : Type}, core.ops.function.FnMut P U8 Bool → ByteIter → P → Result (Bool × ByteIter)

private def searchFromFront {P : Type} (predicate : core.ops.function.FnMut P U8 Bool) :
    Nat → ByteIter → P → Result (Bool × ByteIter)
  | 0, it, _ => .ok (false, it)
  | remaining + 1, it, p => do
    let (item, rest) ← core.slice.iter.IteratorSliceIter.next it
    match item with
    | none => .ok (false, rest)
    | some byte =>
      let (found, p') ← predicate.call_mut p byte
      if found then .ok (true, rest)
      else searchFromFront predicate remaining rest p'

def anyModel : AnyFn := fun predicate it p =>
  searchFromFront predicate (it.slice.val.length - it.i) it p

def AnyPremise (f : AnyFn) : Prop :=
  ∀ {P : Type} (predicate : core.ops.function.FnMut P U8 Bool) (it : ByteIter) (p : P),
    it.i ≤ it.slice.val.length →
      ∀ found rest₀, anyModel predicate it p = .ok (found, rest₀) → ∃ rest, f predicate it p = .ok (found, rest)

abbrev WideningFn := U32 → Result I128

def WideningPremise (f : WideningFn) : Prop :=
  ∀ x : U32, ∃ v, f x = .ok v ∧ v.val = (x.val : Int)

def wideningModel : WideningFn := fun x => .ok (UScalar.hcast .I128 x)

theorem wideningModel_satisfies : WideningPremise wideningModel := by
  intro x
  refine ⟨UScalar.hcast .I128 x, rfl, ?_⟩
  rw [UScalar.hcast_val_eq]
  have := U32.lt_succ_max x
  change Int.bmod (x.val : Int) (2 ^ 128) = _
  apply Int.bmod_eq_of_le_mul_two <;> omega

end StandardLibrary

section Product

def radix : Nat := 2 ^ 64

def wordsValue (words : List U64) : Nat :=
  words.foldr (fun word higher => word.val + radix * higher) 0

private theorem wordsValue_lt (words : List U64) : wordsValue words < radix ^ words.length := by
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

abbrev DigitBuffer := Aeneas.Std.Array U8 78#usize
abbrev CoefficientDigitsFn := Uint256 → DigitBuffer → Result (Usize × DigitBuffer)

def asciiDigits (coefficient : Nat) : List U8 :=
  if coefficient = 0 then [48#u8]
  else
    (Nat.digits 10 coefficient).reverse.pmap
      (fun digit h => U8.ofNatCore (48 + digit) (by
        change 48 + digit < 256
        omega))
      (fun digit membership => Nat.digits_lt_base (by decide : 1 < 10)
        (List.mem_reverse.mp membership))

def CoefficientDigitsPremise (f : CoefficientDigitsFn) : Prop :=
  ∀ coefficient buffer, ∃ first updated,
    f coefficient buffer = .ok (first, updated) ∧
    first.val = 78 - (asciiDigits (coefficientValue coefficient)).length ∧
    updated.val = buffer.val.take first.val ++ asciiDigits (coefficientValue coefficient)

theorem coefficient_lt_decimal (coefficient : Uint256) :
    coefficientValue coefficient < 10 ^ 78 := by
  have wordsFit := wordsValue_lt coefficient.val
  rw [coefficient.property] at wordsFit
  exact Nat.lt_trans wordsFit (by decide)

private theorem asciiDigits_fit (coefficient : Uint256) :
    (asciiDigits (coefficientValue coefficient)).length ≤ 78 := by
  have valueFit := coefficient_lt_decimal coefficient
  unfold asciiDigits
  split
  · decide
  · simpa using (Nat.digits_length_le_iff (by decide : 1 < 10)
        (coefficientValue coefficient)).2 valueFit

private def coefficientDigitsModel : CoefficientDigitsFn := fun coefficient buffer =>
  let digits := asciiDigits (coefficientValue coefficient)
  let first := Usize.ofNat (78 - digits.length) (by scalar_tac)
  let updated := Aeneas.Std.Array.from (buffer.val.take first.val ++ digits) (by
    have fits := asciiDigits_fit coefficient
    change digits.length ≤ 78 at fits
    rw [List.length_append, List.length_take, buffer.property]
    change min (78 - digits.length) 78 + digits.length = 78
    omega)
  .ok (first, updated)

private theorem coefficientDigitsModel_satisfies :
    CoefficientDigitsPremise coefficientDigitsModel := by
  intro coefficient buffer
  refine ⟨_, _, rfl, rfl, ?_⟩
  rw [Aeneas.Std.Array.from_val]

end Product

abbrev DigitCountFn := Uint256 → Result I64
abbrev TrailingZerosFn := Uint256 → U64 → Result U32

def DigitCountPremise (f : DigitCountFn) : Prop :=
  ∀ coefficient, ∃ digits, f coefficient = .ok digits ∧
    digits.val = (Nat.log 10 (coefficientValue coefficient) : Int) + 1

def decimalValuation (n : Nat) : Nat := (PublicClassificationSpecIndependent.stripTens n n).2

theorem pow_dvd_iff_le_valuation {n : Nat} (nonzero : n ≠ 0) (k : Nat) :
    10 ^ k ∣ n ↔ k ≤ decimalValuation n := by
  have factor := PublicClassificationSpecIndependent.stripTens_eq n n
  have reduced := PublicClassificationSpecIndependent.stripTens_not_dvd n n nonzero le_rfl
  let m := (PublicClassificationSpecIndependent.stripTens n n).1
  change n = m * 10 ^ decimalValuation n at factor
  change ¬ 10 ∣ m at reduced
  constructor
  · intro h
    by_contra! larger
    obtain ⟨q, hq⟩ := h
    rw [show k = decimalValuation n + (k - decimalValuation n) by omega,
      pow_add, mul_assoc] at hq
    have cancel : m = 10 ^ (k - decimalValuation n) * q := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 10 ^ decimalValuation n)
      exact (mul_comm _ _).trans (factor.symm.trans hq)
    apply reduced
    refine ⟨10 ^ (k - decimalValuation n - 1) * q, ?_⟩
    conv_lhs => rw [cancel, show k - decimalValuation n =
      (k - decimalValuation n - 1) + 1 by omega, pow_succ', mul_assoc]
  · intro h
    rw [factor, mul_comm]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 10 h) m

theorem decimalValuation_lt (coefficient : Uint256) (nonzero : coefficientValue coefficient ≠ 0) :
    decimalValuation (coefficientValue coefficient) < 78 := by
  by_contra! h
  have divides := (pow_dvd_iff_le_valuation nonzero 78).mpr h
  exact (not_le_of_gt (coefficient_lt_decimal coefficient)) (Nat.le_of_dvd (by omega) divides)

def trailingZerosCount (n limit : Nat) : Nat :=
  if n = 0 then 0 else min (decimalValuation n) limit

def TrailingZerosPremise (f : TrailingZerosFn) : Prop :=
  ∀ coefficient limit, ∃ zeros, f coefficient limit = .ok zeros ∧
    zeros.val = trailingZerosCount (coefficientValue coefficient) limit.val

theorem digitCount_le (coefficient : Uint256) : Nat.log 10 (coefficientValue coefficient) + 1 ≤ 78 := by
  by_cases h : coefficientValue coefficient = 0
  · simp [h]
  · have := (Nat.log_lt_iff_lt_pow (by decide : 1 < (10 : Nat)) h).mpr
      (coefficient_lt_decimal coefficient)
    omega

def digitCountModel : DigitCountFn := fun coefficient =>
  let digits := Nat.log 10 (coefficientValue coefficient) + 1
  .ok (I64.ofIntCore (digits : Int) (by
    have := digitCount_le coefficient
    change -(2 ^ 63 : Int) ≤ (digits : Int) ∧ (digits : Int) < 2 ^ 63
    omega))

theorem digitCountModel_satisfies : DigitCountPremise digitCountModel := by
  intro coefficient
  refine ⟨_, rfl, ?_⟩
  rw [I64.ofInt_val_eq, Nat.cast_add]
  rfl

theorem trailingZerosCount_le (coefficient : Uint256) (limit : Nat) :
    trailingZerosCount (coefficientValue coefficient) limit ≤ 77 := by
  unfold trailingZerosCount
  split
  · exact Nat.zero_le _
  · rename_i nonzero
    exact (min_le_left _ _).trans (by have := decimalValuation_lt coefficient nonzero; omega)

def trailingZerosModel : TrailingZerosFn := fun coefficient limit =>
  .ok (U32.ofNatCore (trailingZerosCount (coefficientValue coefficient) limit.val) (by
    have := trailingZerosCount_le coefficient limit.val
    change trailingZerosCount (coefficientValue coefficient) limit.val < 2 ^ 32
    omega))

theorem trailingZerosModel_satisfies : TrailingZerosPremise trailingZerosModel := by
  intro coefficient limit
  exact ⟨_, rfl, UScalar.ofNatCore_val_eq _⟩

structure ContractsFor (digits : DigitCountFn) (trailingZeros : TrailingZerosFn)
    (widening : WideningFn) : Prop where
  digitCountHolds : DigitCountPremise digits
  trailingZerosHolds : TrailingZerosPremise trailingZeros
  wideningHolds : WideningPremise widening

abbrev Contracts := ContractsFor
  feelite.feelite_decnum.decimal_limb.Uint256.digits
  feelite.feelite_decnum.decimal_factors.Uint256.trailing_decimal_zeros
  feelite.I128.Insts.CoreConvertFromU32.from

structure StorageContracts (classificationPremise selectsWidth : Prop) : Prop where
  classification : classificationPremise
  exponent : selectsWidth → PublicClassificationSpec.I64ToI32Contract
  branch : ∀ (value : Option RestatementView.Classification),
    feelite.core.option.Option.Insts.CoreOpsTry_traitTry.branch value =
      .ok (match value with | none => .Break none | some x => .Continue x)
  fromResidual :
    feelite.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
      feelite.number.NumberStorage none = .ok none

theorem premisesJointlySatisfiable :
    ∃ (digits : DigitCountFn) (trailingZeros : TrailingZerosFn) (widening : WideningFn),
      ContractsFor digits trailingZeros widening :=
  ⟨digitCountModel, trailingZerosModel, wideningModel,
    ⟨digitCountModel_satisfies, trailingZerosModel_satisfies, wideningModel_satisfies⟩⟩

#print axioms premisesJointlySatisfiable

end Feelite.PublicClassificationPremises
