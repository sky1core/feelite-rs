import PublicClassificationPremises
import BoundaryCallerPremises
import DecimalStorage

namespace Feelite.NumberStorageSpec

open Aeneas.Std RestatementView
open feelite.number
open feelite.feelite_decnum.fixed_exact.normalized

def wideValue (v : StoredValue) : WideNumber := ⟨v.1, v.2⟩

def placeResult : NumberStorage → Number
  | .Narrow n => .Narrow n
  | .Wide w => .Wide ⟨w⟩

def Place : Prop :=
  (∀ n slots, NumberStorage.place (.Narrow n) slots = .ok (.Narrow n, slots)) ∧
  (StoreValue → ∀ w slots, ValidSlots slots →
    Run (StoreReturnsAt slots w) (NumberStorage.place (.Wide w) slots)
      (fun (n, out) => n = .Wide ⟨w⟩ ∧ ValidSlots out))

def ExactFields (d : FixedExactDecimal) (out : Number × WideSlots) : Prop :=
  ∃ classification, out.1 = encode (d, classification) ∧ ValidSlots out.2 ∧
    decimal_text.classify_number d.coefficient d.exponent = .ok classification ∧
    PublicClassificationSpec.allowedResult (PublicClassificationSpec.coefficientValue d.coefficient) d.exponent.val classification

abbrev Classifier := PublicClassificationSpec.ClassifyNumberTarget decimal_text.classify_number

def ReturnsAt (slots : WideSlots) (d : FixedExactDecimal) : Prop :=
  SelectsNarrow d ∨ ∃ classification,
    decimal_text.classify_number d.coefficient d.exponent = .ok classification ∧
    StoreReturnsAt slots ⟨d, classification⟩

def FromExact : Prop :=
  Classifier → PublicClassificationSpec.I64ToI32Contract →
  ∀ slots d, ValidSlots slots → (¬ SelectsNarrow d → StoreValue) →
    Run (ReturnsAt slots d) (Number.from_exact slots d) (ExactFields d)

def fromPartsFields (d : FixedExactDecimal) : FixedExactDecimal :=
  if coefficientValue d = 0 then { d with exponent := 0#i64, negative := false } else d

def FromFixed : Prop :=
  Classifier → PublicClassificationSpec.I64ToI32Contract →
  ∀ slots (d : FixedExactDecimal), ValidSlots slots →
    let f := fromPartsFields d
    (¬ SelectsNarrow f → StoreValue) →
    Run (ReturnsAt slots f) (Number.from_fixed slots d.coefficient d.exponent d.negative) (ExactFields f)

def StoredCases {ε : Type} (run : Result (core.result.Result Number ε × WideSlots))
    (onError : Result ε) (d : FixedExactDecimal) (slots : WideSlots) : Prop :=
  (DecimalStorage.Fits 76 (value d) →
    ∃ n out, run = .ok (.Ok n, out) ∧ ExactFields d (n, out)) ∧
  (¬ DecimalStorage.Fits 76 (value d) →
    run = Aeneas.Std.bind onError (fun e => .ok (.Err e, slots)))

def StoreContracts (classification : Prop) : Prop :=
  ∀ d : FixedExactDecimal, PublicClassificationPremises.StorageContracts classification (DecimalStorage.Fits 76 (value d))

def StoreExactPremises : Prop :=
  BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse

def ExactStoreContracts (classification : Prop) : Prop :=
  StoreContracts classification ∧ StoreExactPremises

def FixedStorageReturnsAt (slots : WideSlots) (d : FixedExactDecimal) : Prop :=
  SelectsNarrow d ∨
    ∀ w, feelite.number.decimal_text.stored_number d = .ok (some (.Wide w)) →
      StoreReturnsAt slots w

def StorageReturnsAt (slots : WideSlots)
    (d : feelite.feelite_decnum.fixed_exact.normalized.ExactDecimal) : Prop :=
  let choice := match d with
    | .Narrow n => feelite.number.decimal_text.stored_narrow_number n
    | .Wide f => feelite.number.decimal_text.stored_number f
  SelectsNarrow (toFixed d) ∨
    ∀ w, choice = .ok (some (.Wide w)) → StoreReturnsAt slots w

def StoreExactFor (classificationPremise : Prop) : Prop :=
  BoundaryCallerPremises.OkOrElsePremise BoundaryCallerPremises.extractedOkOrElse →
  ∀ slots span operation d,
    let f := toFixed d
    PublicClassificationPremises.StorageContracts classificationPremise (DecimalStorage.Fits 76 (value f)) →
    let run := feelite.eval.numeric.store_exact slots span operation d
    (DecimalStorage.Fits 76 (value f) → ValidSlots slots →
      (¬ SelectsNarrow f → StoreValue) →
      Run (ReturnsAt slots f) run (fun (result, out) =>
        ∃ n, result = .Ok n ∧ ExactFields f (n, out))) ∧
    (¬ DecimalStorage.Fits 76 (value f) →
      run = Aeneas.Std.bind (feelite.eval.numeric.range_overflow span operation)
        (fun e => .ok (.Err e, slots)))

def StoreExact : Prop := StoreExactFor PublicClassificationPremises.Contracts

def Selected : Prop :=
  PublicClassificationSpec.I64ToI32Contract → ∀ d classification,
    ∃ storage, NumberStorage.select d classification = .ok storage ∧
      placeResult storage = encode (d, classification) ∧
      storageFields storage = (d, classification) ∧
      (SelectsNarrow d ↔ ∃ n, storage = .Narrow n)

def WideSlotsStore : Prop :=
  StoreValue → ∀ slots w, ValidSlots slots →
    Run (StoreReturnsAt slots w)
      (WideSlots.store slots w)
      (fun (p, out) => p = ⟨w⟩ ∧ ValidSlots out)

end Feelite.NumberStorageSpec
