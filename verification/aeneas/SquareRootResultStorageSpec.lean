import DivisionNormalize
import SquareRootResultStorageTarget

namespace Feelite.SquareRootResultStorageSpec

open Aeneas Aeneas.Std
open DivisionSpec (decimalValue exactValue)
open DivisionCorePremises (wordsValue WordIter rPositionModel mapOrModel)
open private extractedMapOr extractedRPosition from DivisionCorePremises

abbrev Words := Slice U64
abbrev OwnedNormalizeFn := alloc.vec.Vec U64 → Usize → I128 → Bool →
  Result (core.result.Result FixedExactDecimal feelite_decnum.fixed_exact.normalized.FixedExactError)

structure Dependencies where
  rPosition : WordIter → Result (Option Usize × WordIter)
  mapOr : Option Usize → Result Usize
  normalize : OwnedNormalizeFn

structure ContractsFor (d : Dependencies) : Prop where
  rPosition : ∀ it, it.i = 0 →
    ∀ i rest₀, rPositionModel it = .ok (i, rest₀) → ∃ rest, d.rPosition it = .ok (i, rest)
  mapOr : d.mapOr none = .ok 0#usize ∧
    ∀ i, i.val < Usize.max → d.mapOr (some i) = mapOrModel (some i)
  normalize : ∀ words used e neg,
    (∀ last, (words.val.take used.val).getLast? = some last → last.val ≠ 0) →
    used.val ≤ words.val.length → Domain e.val →
    let q := decimalValue (wordsValue (words.val.take used.val)) e.val
    let value := if neg then -q else q
    ∃ result, d.normalize words used e neg = .ok result ∧
      match result with
      | .Ok x => exactValue x = value
      | .Err .Unrepresentable => ¬ ∃ x, exactValue x = value

def StoreUsesPrefix (store : Kernel) (normalize : OwnedNormalizeFn) : Prop :=
  ∀ (words : alloc.vec.Vec U64) (rootLen : Usize) (exponent : I128),
    rootLen.val ≤ words.val.length →
    ∃ (inputPrefix : Words) (used : Usize),
      inputPrefix.val = words.val.take rootLen.val ∧
      feelite_decnum.payload.integer_words inputPrefix = .ok used ∧
      used.val ≤ rootLen.val ∧
      wordsValue (words.val.take used.val) = wordsValue inputPrefix.val ∧
      store words rootLen exponent = Std.bind (normalize words used exponent false)
        (fun result => match result with
          | .Ok value => .ok (.Ok value)
          | .Err .Unrepresentable => .ok (.Err .CoefficientOverflow))

noncomputable def extracted : Dependencies where
  rPosition := extractedRPosition
  mapOr := extractedMapOr
  normalize := feelite_decnum.fixed_exact.normalized.normalize_words

def Satisfiable : Prop := ∃ d, ContractsFor d

def Statement : Prop :=
  ContractsFor extracted → Target feelite_decnum.fixed_sqrt.store_scaled_root

end Feelite.SquareRootResultStorageSpec
