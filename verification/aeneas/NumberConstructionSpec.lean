import DecimalTextRenderingSpec
import NumberStorageSpec
import Mathlib.Data.Nat.Digits.Lemmas

namespace Feelite.NumberConstructionSpec

open Aeneas.Std
open RestatementView
open PublicClassificationSpecIndependent (Decimal signedValue Allowed Publishable valueOf)
open feelite.feelite_decnum (Uint256)
open feelite.number (Number WideSlots)
open feelite.number.literal (DecimalDigits)

abbrev Build := Result Number
abbrev SlotBuild := Result (Number × WideSlots)
abbrev FromParts := WideSlots → Uint256 → I64 → Bool → SlotBuild
abbrev FromParsed := U128 → I32 → Bool → Build

def parsedValue (c : U128) (e : I32) (neg : Bool) : ℚ :=
  (if neg then -1 else 1) * valueOf c.val e.val

def StoredAs (q : ℚ) (n : Number) : Prop :=
  signedValue (stored n).1 = q ∧ Allowed q (stored n).2

def Stores (q : ℚ) (action : Build) : Prop := ∃ n, action = .ok n ∧ StoredAs q n

def Integers (fromSigned : I64 → Build) (fromUnsigned : U64 → Build) : Prop :=
  (∀ x, Stores (x.val : ℚ) (fromSigned x)) ∧
  (∀ x, Stores (x.val : ℚ) (fromUnsigned x))

def Fixed (fromFixed : FromParts) : Prop :=
  ∀ slots (d : Decimal), ValidSlots slots →
    withSlots (fromFixed slots d.coefficient d.exponent d.negative) (StoredAs (signedValue d))

def Parsed (fromParsed : FromParsed) : Prop :=
  ∀ c e neg, Publishable (parsedValue c e neg) →
    Stores (parsedValue c e neg) (fromParsed c e neg)

def prefixDigits (d : DecimalDigits) : List Nat :=
  (d.digits.val.take d.kept.val).map (fun b => b.val)

def literalValue (d : DecimalDigits) : ℚ :=
  (if d.negative then -1 else 1) *
    valueOf (Nat.ofDigits 10 (prefixDigits d).reverse) d.exponent.val

def DecimalPrefix (d : DecimalDigits) : Prop :=
  d.kept.val ≤ 38 ∧ ∀ digit ∈ prefixDigits d, digit < 10

def Literal (convert : DecimalDigits → Build) : Prop :=
  ∀ d, DecimalPrefix d → Publishable (literalValue d) → Stores (literalValue d) (convert d)

def LiteralBounds : Prop :=
  ∀ d, DecimalPrefix d →
    (d.kept.val = 0 ∨ (-38 ≤ d.exponent.val ∧ (d.kept.val : Int) + d.exponent.val ≤ 38)) →
    Publishable (literalValue d)

def UnaryResult (f : ℚ → ℚ) (v : StoredValue) (m : Number) : Prop :=
  let w := stored m
  signedValue w.1 = f (signedValue v.1) ∧
    (Allowed (signedValue v.1) v.2 → Allowed (f (signedValue v.1)) w.2)

def Unary (op : WideSlots → Number → SlotBuild) (f : ℚ → ℚ) : Prop :=
  ∀ slots n, ValidSlots slots → let v := stored n
    withSlots (op slots n) (UnaryResult f v)

def Signs (negate absolute : WideSlots → Number → SlotBuild) : Prop :=
  Unary negate (fun q => -q) ∧ Unary absolute (fun q => |q|)

def ReadsText (q : ℚ) (n : Number) (format : DecimalTextRenderingSpec.Formatter) : Prop :=
  StoredAs q n ∧ ∀ cap, ∃ result, format n cap = .ok result ∧ DecimalTextRenderingSpec.AllowedText q cap.val result

def Text (q : ℚ) (action : Build) (format : DecimalTextRenderingSpec.Formatter) : Prop :=
  ∃ n, action = .ok n ∧ ReadsText q n format

def OutputPaths (fromSigned : I64 → Build) (fromUnsigned : U64 → Build)
    (fromFixed : FromParts) (fromParsed : FromParsed) (convert : DecimalDigits → Build)
    (negate absolute : WideSlots → Number → SlotBuild) (format : DecimalTextRenderingSpec.Formatter) : Prop :=
  (∀ x, Text (x.val : ℚ) (fromSigned x) format) ∧
  (∀ x, Text (x.val : ℚ) (fromUnsigned x) format) ∧
  (∀ slots (d : Decimal), ValidSlots slots →
    withSlots (fromFixed slots d.coefficient d.exponent d.negative)
      (fun n => ReadsText (signedValue d) n format)) ∧
  (∀ c e neg, Publishable (parsedValue c e neg) →
    Text (parsedValue c e neg) (fromParsed c e neg) format) ∧
  (∀ d, DecimalPrefix d → Publishable (literalValue d) →
    Text (literalValue d) (convert d) format) ∧
  (∀ slots n, ValidSlots slots → let v := stored n
    Allowed (signedValue v.1) v.2 →
    withSlots (negate slots n) (fun m => ReadsText (-signedValue v.1) m format)) ∧
  (∀ slots n, ValidSlots slots → let v := stored n
    Allowed (signedValue v.1) v.2 →
    withSlots (absolute slots n) (fun m => ReadsText |signedValue v.1| m format))

end Feelite.NumberConstructionSpec
