import NumberLiteral
import NumberPadding
import DecimalTextRenderingFinalStatementTypes

namespace Feelite.NumberConstructionFinalStatementTypes

open Aeneas.Std RestatementView
open PublicClassificationSpecIndependent (Decimal signedValue Allowed Publishable)
open DecimalTextRenderingFinalStatementTypes (DecimalText published)
open NumberConstructionSpec
open NumberStorageSpec (fromPartsFields)
open feelite.number (Number WideSlots)
open feelite.number.literal (DecimalDigits)

def integers : Prop :=
  (BoundaryCallerPremises.UnsignedAbsPremise feelite.core.num.I64.unsigned_abs →
    ∀ x, Stores (x.val : ℚ) (Number.from_i64 x)) ∧
  (∀ x, Stores (x.val : ℚ) (Number.from_u64 x))

def FixedTarget : Prop :=
  PublicClassificationSpec.I64ToI32Contract → ∀ slots (d : Decimal), ValidSlots slots →
    let f := fromPartsFields d
    (¬ SelectsNarrow f → StoreValue) →
    Run (NumberStorageSpec.ReturnsAt slots f)
      (Number.from_fixed slots d.coefficient d.exponent d.negative)
      (fun (n, out) => ValidSlots out ∧
        ∃ classification, n = encode (f, classification) ∧ StoredAs (signedValue d) n)

def fixed : Prop := PublicClassificationPremises.Contracts → FixedTarget

def parsed : Prop := Parsed Number.from_parsed_literal

def literal : Prop :=
  NumberLiteral.FoldPremise NumberLiteral.actualFold → Literal DecimalDigits.into_number

def ReadsPrint (q : ℚ) (n : Number) (format : Number → Result DecimalText) : Prop :=
  StoredAs q n ∧ ∃ result, format n = .ok result ∧ published q result

def Prints (q : ℚ) (action : Build) (format : Number → Result DecimalText) : Prop :=
  ∃ n, action = .ok n ∧ ReadsPrint q n format

def PrintPaths (fromSigned : I64 → Build) (fromUnsigned : U64 → Build)
    (fromFixed : FromParts) (fromParsed : FromParsed) (convert : DecimalDigits → Build)
    (negate absolute : WideSlots → Number → SlotBuild) (format : Number → Result DecimalText) : Prop :=
  (∀ x, Prints (x.val : ℚ) (fromSigned x) format) ∧
  (∀ x, Prints (x.val : ℚ) (fromUnsigned x) format) ∧
  (∀ slots (d : Decimal), ValidSlots slots →
    withSlots (fromFixed slots d.coefficient d.exponent d.negative)
      (fun n => ReadsPrint (signedValue d) n format)) ∧
  (∀ c e neg, Publishable (parsedValue c e neg) →
    Prints (parsedValue c e neg) (fromParsed c e neg) format) ∧
  (∀ d, DecimalPrefix d → Publishable (literalValue d) →
    Prints (literalValue d) (convert d) format) ∧
  (∀ slots n, ValidSlots slots → let v := stored n
    Allowed (signedValue v.1) v.2 →
    withSlots (negate slots n) (fun m => ReadsPrint (-signedValue v.1) m format)) ∧
  (∀ slots n, ValidSlots slots → let v := stored n
    Allowed (signedValue v.1) v.2 →
    withSlots (absolute slots n) (fun m => ReadsPrint |signedValue v.1| m format))

def prefixText : Prop :=
  DecimalTextRenderingPremises.Contracts → NumberLiteral.FoldPremise NumberLiteral.actualFold →
    ∀ d, DecimalPrefix d →
      (d.kept.val = 0 ∨ (-38 ≤ d.exponent.val ∧ (d.kept.val : Int) + d.exponent.val ≤ 38)) →
      Prints (literalValue d) (DecimalDigits.into_number d) Number.to_decimal_text

def SignFields (n : Number) (negative : Bool) (d : Decimal) : Prop :=
  match n with
  | .Narrow _ =>
    let source := (stored n).1
    let c := coefficientValue source
    let (stripped, removed) := PublicClassificationSpecIndependent.stripTens c c
    d = fromPartsFields {
      coefficient := Array.make 4#usize
        [⟨BitVec.ofNat 64 stripped⟩, ⟨BitVec.ofNat 64 (stripped / 2^64)⟩, 0#u64, 0#u64]
      exponent := ⟨BitVec.ofInt 64 (source.exponent.val + (removed : Int))⟩
      negative }
  | .Wide _ =>
    ∃ stripped, feelite.feelite_decnum.fixed_exact.normalized.FixedExactDecimal.without_padding (stored n).1 = .ok stripped ∧
      d = fromPartsFields { stripped with negative }

def SignedResult (slots : WideSlots) (n : Number) (negative : Bool)
    (run : SlotBuild) (post : Number → Prop) : Prop :=
  ((coefficientValue (stored n).1 ≠ 0 ∨ ¬ IsNarrow n) → PublicClassificationSpec.I64ToI32Contract) →
  (¬ IsNarrow n → WideReads) →
  ∀ d, SignFields n negative d →
    (¬ SelectsNarrow d → StoreValue) →
    Run (SelectsNarrow d ∨ StoreReturnsAt slots ⟨d, (stored n).2⟩) run
      (fun (m, out) => ValidSlots out ∧ m = encode (d, (stored n).2) ∧ post m)

def SignsTarget : Prop :=
  ∀ slots n, ValidSlots slots →
    let v := stored n
    (∃ d, SignFields n (!v.1.negative) d) ∧ (∃ d, SignFields n false d) ∧
    SignedResult slots n (!v.1.negative) (Number.negated n slots)
      (UnaryResult (fun q => -q) v) ∧
    SignedResult slots n false (Number.absolute n slots)
      (UnaryResult (fun q => |q|) v)

def signs : Prop := NumberPadding.Contracts → SignsTarget

def outputs : Prop :=
  DecimalTextRenderingPremises.Contracts → NumberLiteral.FoldPremise NumberLiteral.actualFold →
    NumberPadding.Contracts →
    (BoundaryCallerPremises.UnsignedAbsPremise feelite.core.num.I64.unsigned_abs →
      ∀ x, Prints (x.val : ℚ) (Number.from_i64 x) Number.to_decimal_text) ∧
    (∀ x, Prints (x.val : ℚ) (Number.from_u64 x) Number.to_decimal_text) ∧
    (∀ slots (d : Decimal), ValidSlots slots →
      let f := fromPartsFields d
      PublicClassificationSpec.I64ToI32Contract → (¬ SelectsNarrow f → StoreValue ∧ WideReads) →
      Run (NumberStorageSpec.ReturnsAt slots f)
        (Number.from_fixed slots d.coefficient d.exponent d.negative)
        (fun (n, out) => ValidSlots out ∧
          ∃ classification, n = encode (f, classification) ∧
            ReadsPrint (signedValue d) n Number.to_decimal_text)) ∧
    (∀ c e neg, Publishable (parsedValue c e neg) →
      Prints (parsedValue c e neg) (Number.from_parsed_literal c e neg) Number.to_decimal_text) ∧
    (∀ d, DecimalPrefix d → Publishable (literalValue d) →
      Prints (literalValue d) (DecimalDigits.into_number d) Number.to_decimal_text) ∧
    (∀ slots n, ValidSlots slots →
      let v := stored n
      Allowed (signedValue v.1) v.2 →
      (∀ d, SignFields n (!v.1.negative) d → ¬ SelectsNarrow d → WideReads) →
      SignedResult slots n (!v.1.negative) (Number.negated n slots)
        (fun m => ReadsPrint (-signedValue v.1) m Number.to_decimal_text)) ∧
    (∀ slots n, ValidSlots slots →
      let v := stored n
      Allowed (signedValue v.1) v.2 →
      (∀ d, SignFields n false d → ¬ SelectsNarrow d → WideReads) →
      SignedResult slots n false (Number.absolute n slots)
        (fun m => ReadsPrint |signedValue v.1| m Number.to_decimal_text))

def jointlySatisfiable : Prop :=
  ∀ E : Type,
    ∃ (digits : PublicClassificationPremises.DigitCountFn) (trailingZeros : PublicClassificationPremises.TrailingZerosFn)
      (widening : PublicClassificationPremises.WideningFn) (writer : PublicClassificationPremises.CoefficientDigitsFn)
      (render : DecimalTextRenderingPremises.RenderFn) (utf : DecimalTextRenderingHost.Utf8Fn E) (own : DecimalTextRenderingHost.OwnedFn)
      (fold : NumberLiteral.FoldFn) (padding : DecimalPadding.RemoveFn)
      (absDiff : NumberPadding.AbsDiffFn) (fromU32 : NumberPadding.FromU32Fn),
      DecimalTextRenderingPremises.ContractsFor digits trailingZeros widening writer render utf own ∧
      NumberLiteral.FoldPremise fold ∧ NumberPadding.ContractsFor padding absDiff fromU32

end Feelite.NumberConstructionFinalStatementTypes
