import DecnumIntegerProbe
import PremiseModels
import SliceSearch

namespace Feelite.IntegerProjectionPremises

open Aeneas Aeneas.Std
open Feelite.ExactComparisonPremiseModels
open Feelite.NumberMultiply (radix)

section StandardLibrary

abbrev ThenSomeFn := ∀ {T : Type}, Bool → T → Result (Option T)
abbrev MapOrFn :=
  ∀ {T U F : Type}, core.ops.function.FnOnce F T U → Option T → U → F → Result U
abbrev WordIter := core.slice.iter.Iter U64
abbrev RPositionFn :=
  ∀ {P : Type}, core.ops.function.FnMut P U64 Bool →
    WordIter → P → Result (Option Usize × WordIter)

def thenSomeModel : ThenSomeFn := fun flag value =>
  .ok (if flag then some value else none)

def mapOrModel : MapOrFn := fun callback value defaultValue f =>
  match value with
  | none => .ok defaultValue
  | some x => callback.call_once f x

def ThenSomePremise (f : ThenSomeFn) : Prop :=
  ∀ {T : Type} (flag : Bool) (value : T), f flag value = thenSomeModel flag value

def MapOrPremise (f : MapOrFn) : Prop :=
  ∀ {T U F : Type} (callback : core.ops.function.FnOnce F T U)
    (value : Option T) (defaultValue : U) (closure : F),
    f callback value defaultValue closure = mapOrModel callback value defaultValue closure

def RPositionPremise (f : RPositionFn) : Prop :=
  Feelite.SliceSearch.LastIndex (@f Unit)

abbrev FirstFn := Slice U64 → Result (Option U64)

def FirstPremise (first : FirstFn) : Prop :=
  ∀ s : Slice U64, first s = .ok s.val[0]?

end StandardLibrary

section Product

abbrev DivWordFn := Slice U64 → U64 → Result (U64 × Slice U64)

def wordsValue (words : List U64) : Nat :=
  words.foldr (fun word higher => word.val + radix * higher) 0

def DivWordPremise (f : DivWordFn) : Prop :=
  ∀ words divisor, 1 ≤ words.val.length → words.val.length ≤ 4 →
    (∃ k : Nat, 1 ≤ k ∧ k ≤ 19 ∧ divisor.val = 10 ^ k) → ∃ remainder quotient,
    f words divisor = .ok (remainder, quotient) ∧
    quotient.val.length = words.val.length ∧
    wordsValue words.val = wordsValue quotient.val * divisor.val + remainder.val ∧
    remainder.val < divisor.val

private theorem radix_pos : 0 < radix := by decide

private def encodeWords : Nat → Nat → List U64
  | 0, _ => []
  | length + 1, n =>
    U64.ofNatCore (n % radix) (Nat.mod_lt _ radix_pos) :: encodeWords length (n / radix)

private theorem encodeWords_length (length n : Nat) : (encodeWords length n).length = length := by
  induction length generalizing n with
  | zero => rfl
  | succ length ih => simp [encodeWords, ih]

private theorem wordsValue_encode (length n : Nat) (bound : n < radix ^ length) :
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
  intro words divisor _ _ ⟨k, _, _, power⟩
  have positive : 0 < divisor.val := power ▸ Nat.pow_pos (by decide)
  rw [divWordModel, dite_eq_left positive]
  refine ⟨_, _, rfl, ?_, ?_, Nat.mod_lt _ positive⟩
  · rw [Slice.from_val, encodeWords_length]
  · rw [Slice.from_val, wordsValue_encode]
    · let n := wordsValue words.val
      change n = n / divisor.val * divisor.val + n % divisor.val
      rw [Nat.mul_comm (_ / divisor.val), Nat.add_comm, Nat.mod_add_div]
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) (wordsValue_lt words.val)

end Product

structure ContractsFor (thenSome : ThenSomeFn) (mapOr : MapOrFn)
    (rPosition : RPositionFn)
    (intrinsic : IntrinsicFn) (firstMut : FirstMutFn.{0})
    (divWord : DivWordFn) : Prop where
  thenSomeHolds : ThenSomePremise thenSome
  mapOrHolds : MapOrPremise mapOr
  rPositionHolds : RPositionPremise rPosition
  intrinsicHolds : IntrinsicPremise intrinsic
  firstMutHolds : FirstMutPremise firstMut
  divWordHolds : DivWordPremise divWord

noncomputable abbrev extractedRPosition : RPositionFn := fun predicate it p =>
  feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition
    predicate
    (feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsExact_sizeExactSizeIteratorSharedT U64)
    (feelite_decnum.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U64)
    it p

structure Contracts : Prop where
  mapOrHolds : MapOrPremise feelite_decnum.core.option.Option.map_or
  rPositionHolds : RPositionPremise extractedRPosition
  intrinsicHolds : IntrinsicPremise feelite.core.num.U64.carrying_mul_add
  firstMutHolds : FirstMutPremise.{0} feelite.core.slice.Slice.first_mut
  divWordHolds : DivWordPremise feelite_decnum.div_word.div_word_in_place

theorem premisesJointlySatisfiable :
    ∃ (thenSome : ThenSomeFn) (mapOr : MapOrFn)
      (rPosition : RPositionFn)
      (intrinsic : IntrinsicFn) (firstMut : FirstMutFn.{0})
      (divWord : DivWordFn) (first : FirstFn),
      ContractsFor thenSome mapOr rPosition intrinsic firstMut divWord ∧
        FirstPremise first := by
  obtain ⟨intrinsic, intrinsicHolds⟩ := intrinsic_satisfiable
  obtain ⟨firstMut, firstMutHolds⟩ := first_mut_satisfiable
  exact ⟨thenSomeModel, mapOrModel,
    fun p it state => Feelite.SliceSearch.model p it.slice.val.length it state,
    intrinsic, firstMut, divWordModel, (fun s => .ok s.val[0]?),
    ⟨fun _ _ => rfl, fun _ _ _ _ => rfl,
      Feelite.SliceSearch.model_satisfies, intrinsicHolds, firstMutHolds,
      divWordModel_satisfies⟩, fun _ => rfl⟩

#print axioms premisesJointlySatisfiable

end Feelite.IntegerProjectionPremises
