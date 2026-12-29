import PublicClassificationSpecIndependent
import RestatementView

namespace Feelite.DecimalTextRenderingSpec

open Aeneas.Std RestatementView
open PublicClassificationSpecIndependent (Decimal IsNormalForm signedValue Publishable Allowed)
open feelite.number (Number NumberFormatError WideSlots)

abbrev TextResult := core.result.Result String NumberFormatError
abbrev Formatter := Number → Usize → Result TextResult
abbrev Store := WideSlots → Decimal → Result (Number × WideSlots)

def normalCodes (mantissa exponent : Int) : List Nat :=
  let digits := (Nat.digits 10 mantissa.natAbs).reverse.map (48 + ·)
  let places := (-exponent).toNat
  let unsigned := List.replicate (places + 1 - digits.length) 48 ++ digits ++
    List.replicate exponent.toNat 48
  let split := unsigned.length - places
  (if mantissa < 0 then [45] else []) ++ unsigned.take split ++
    if places = 0 then [] else 46 :: unsigned.drop split

def Plain (q : ℚ) (codes : List Nat) : Prop :=
  (q = 0 ∧ codes = [48]) ∨
  ∃ m t, IsNormalForm q m t ∧ codes = normalCodes m t

def AllowedText (q : ℚ) (cap : Nat) : TextResult → Prop
  | .Ok text => Publishable q ∧ ∃ codes, Plain q codes ∧
      codes.length ≤ cap ∧ text = String.ofList (codes.map Char.ofNat)
  | .Err .OutputTooLarge => Publishable q ∧ ∃ codes, Plain q codes ∧ cap < codes.length
  | .Err .Overflow => Allowed q (.Err .Overflow)
  | .Err .FractionalPrecision => Allowed q (.Err .FractionalPrecision)
  | .Err .Precision => Allowed q (.Err .Precision)

def StoredTarget (format : Formatter) : Prop :=
  ∀ n cap, let v := stored n
    Allowed (signedValue v.1) v.2 →
      ∃ result, format n cap = .ok result ∧ AllowedText (signedValue v.1) cap.val result

def Target (store : Store) (format : Formatter) : Prop :=
  ∀ slots d cap, ValidSlots slots →
    withSlots (store slots d) fun n =>
      let v := stored n
      ∃ result, signedValue v.1 = signedValue d ∧
        Allowed (signedValue d) v.2 ∧ format n cap = .ok result ∧
        AllowedText (signedValue d) cap.val result

end Feelite.DecimalTextRenderingSpec
