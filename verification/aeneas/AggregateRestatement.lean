import RestatementView
import DecimalStorage
import RootCallers

namespace Feelite.AggregateRestatement

open Aeneas Aeneas.Std RestatementView
open feelite.number (Number)
open feelite.feelite_decnum.fixed_exact.normalized (FixedExactDecimal)
open RootCall.value (Value)

def NumericSlice (xs : Slice Value) (ns : List Number) : Prop :=
  xs.val = ns.map Value.Number

def Balanced {α : Type} (xs : List α) (high : α) (low : Option α) : Prop :=
  ∃ before after : List α, before.length = after.length ∧
    xs = before ++ low.toList ++ high :: after

def toRational (v : StoredValue) : ℚ := RestatementView.value v.1

def PositionOrder (vs : List StoredValue) (positions : List Nat) : Prop :=
  positions.Perm (List.range vs.length) ∧
  positions.Pairwise (fun i j =>
    ∃ a b, vs[i]? = some a ∧ vs[j]? = some b ∧
      (toRational a < toRational b ∨ (toRational a = toRational b ∧ i < j)))

def Middle (input : List ℚ) (high : StoredValue) (low : Option StoredValue) : Prop :=
  ∀ ys : List ℚ, ys.Perm input → ys.Pairwise (· ≤ ·) →
    Balanced ys (toRational high) (low.map toRational)

def Selected (ns : List Number) (vs : List StoredValue)
    (high : Number) (low : Option Number) : Prop :=
  ∃ positions i j,
    PositionOrder vs positions ∧ Balanced positions i j ∧
      ns[i]? = some high ∧
      (match j, low with
       | none, none => True
       | some k, some n => ns[k]? = some n
       | _, _ => False)

def ReadPair (high : Number) (low : Option Number)
    (upper : StoredValue) (lower : Option StoredValue) : Prop :=
  stored high = upper ∧
    (match low, lower with
     | none, none => True
     | some n, some v => stored n = v
     | _, _ => False)

def Stable (ns : List Number) (vs : List StoredValue) (ys : List Number) : Prop :=
  ∃ ps, PositionOrder vs ps ∧ ps.mapM (fun i => ns[i]?) = some ys

end Feelite.AggregateRestatement
