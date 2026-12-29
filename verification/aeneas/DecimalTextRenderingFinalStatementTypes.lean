import DecimalTextRenderingPremises
import NumberStorageSpec

namespace Feelite.DecimalTextRenderingFinalStatementTypes

open Aeneas.Std RestatementView
open PublicClassificationSpecIndependent (Decimal signedValue Publishable Allowed)
open DecimalTextRenderingSpec DecimalTextRenderingPremises
open feelite.number (Number WideSlots)

abbrev DecimalText := core.result.Result String feelite.number.render_segments.DigitDomain

def published (q : ℚ) : DecimalText → Prop
  | .Ok text => Publishable q ∧ ∃ codes, Plain q codes ∧
      codes.length ≤ 41 ∧ text = String.ofList (codes.map Char.ofNat)
  | .Err e => Allowed q (.Err e)

abbrev Render := Number → Result DecimalText

def StoredPrinting (format : Render) : Prop :=
  ∀ n, let v := RestatementView.stored n
    Allowed (signedValue v.1) v.2 →
      ∃ result, format n = .ok result ∧ published (signedValue v.1) result

def Printed (format : Render) (d : Decimal) (n : Number) (result : DecimalText) : Prop :=
  let v := RestatementView.stored n
  signedValue v.1 = signedValue d ∧ Allowed (signedValue d) v.2 ∧
    format n = .ok result ∧ published (signedValue d) result

def FullPrinting (store : Store) (format : Render) : Prop :=
  ∀ slots d, ValidSlots slots →
    withSlots (store slots d) fun n => ∃ result, Printed format d n result

def StoredTarget : Prop :=
  ∀ n, (¬ IsNarrow n → WideReads) →
    let v := RestatementView.stored n
    Allowed (signedValue v.1) v.2 →
      ∃ result, Number.to_decimal_text n = .ok result ∧ published (signedValue v.1) result

def FullTarget : Prop :=
  PublicClassificationSpec.I64ToI32Contract → ∀ slots d, ValidSlots slots →
    (¬ SelectsNarrow d → StoreValue ∧ WideReads) →
    Run (NumberStorageSpec.ReturnsAt slots d) (Number.from_exact slots d)
      (fun (n, out) => ValidSlots out ∧
        ∃ classification, n = encode (d, classification) ∧
          ∃ result, Printed Number.to_decimal_text d n result)

def ExactBytes (d : Decimal) (result : DecimalText) : Prop :=
  ∃ codes, Plain (signedValue d) codes ∧ 1 ≤ codes.length ∧ codes.length ≤ 41 ∧
    (String.ofList (codes.map Char.ofNat)).toUTF8.data.toList.map UInt8.toNat = codes ∧
    (String.ofList (codes.map Char.ofNat)).toUTF8.size = codes.length ∧
    result = .Ok (String.ofList (codes.map Char.ofNat))

def ByteAccuracy : Prop :=
  ∀ slots d, ValidSlots slots → Publishable (signedValue d) →
    (¬ SelectsNarrow d → StoreValue ∧ WideReads) →
    Run (SelectsNarrow d ∨ StoreReturnsAt slots ⟨d, .Ok ()⟩) (Number.from_exact slots d)
      (fun (n, out) => ValidSlots out ∧ n = encode (d, .Ok ()) ∧
        ∃ result, Number.to_decimal_text n = .ok result ∧ ExactBytes d result)

def ByteExactTarget : Prop := PublicClassificationSpec.I64ToI32Contract → ByteAccuracy

def RepresentationIndependence : Prop :=
  ∀ slotsA slotsB (a b : Decimal),
    ValidSlots slotsA → ValidSlots slotsB → Publishable (signedValue a) →
    signedValue a = signedValue b →
    let runA := do
      let (n, _) ← Number.from_exact slotsA a
      Number.to_decimal_text n
    let runB := do
      let (n, _) ← Number.from_exact slotsB b
      Number.to_decimal_text n
    (((¬ (SelectsNarrow a ∧ SelectsNarrow b)) → StoreValue ∧ WideReads) →
      ∀ ra rb, runA = .ok ra → runB = .ok rb → ra = rb) ∧
    ((¬ SelectsNarrow a → StoreValue ∧ WideReads) →
      (SelectsNarrow a ∨ StoreReturnsAt slotsA ⟨a, .Ok ()⟩) → ∃ r, runA = .ok r) ∧
    ((¬ SelectsNarrow b → StoreValue ∧ WideReads) →
      (SelectsNarrow b ∨ StoreReturnsAt slotsB ⟨b, .Ok ()⟩) → ∃ r, runB = .ok r)

def RepresentationTarget : Prop := PublicClassificationSpec.I64ToI32Contract → RepresentationIndependence

def stored : Prop := Contracts → StoredTarget

def full : Prop := Contracts → FullTarget

def byteExact : Prop := Contracts → ByteExactTarget

def representation : Prop := Contracts → RepresentationTarget

end Feelite.DecimalTextRenderingFinalStatementTypes
