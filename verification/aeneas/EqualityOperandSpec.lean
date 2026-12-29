import DecimalOrderSpec

namespace Feelite.EqualityOperandSpec

open Aeneas Aeneas.Std
open feelite.value (Value)
open feelite.eval.builtin_collection_equal (check_operands scalar_identical)
open feelite.diagnostic (Span)
open feelite.number (Number)
open NumberCompareTarget (expectedSign)
open OrderRestatementView

inductive Kind where
  | null | string | number | boolean | list | context | function
  deriving DecidableEq

def kind : Value → Kind
  | .Null => .null
  | .String _ => .string
  | .Number _ => .number
  | .Boolean _ => .boolean
  | .List _ => .list
  | .Context _ => .context
  | .Function _ => .function

def Tags {α : Type} (read : Value → Result α) (eq : α → α → Result Bool) : Prop :=
  ∀ a b : Value, (do
    let x ← read a
    let y ← read b
    eq x y) = Result.ok (decide (kind a = kind b))

def TagContract : Prop :=
  Tags core.mem.discriminant core.mem.Discriminant.Insts.CoreCmpPartialEqDiscriminant.eq

def Satisfiable : Prop :=
  ∃ (α : Type) (read : Value → Result α) (eq : α → α → Result Bool), Tags read eq

def direct (a b : Value) : Prop :=
  kind a = .null ∨ kind b = .null ∨ kind a = kind b

def Allowed (a b x y : Value) : Prop :=
  direct a b ∧ x = a ∧ y = b

def Accepted : Prop :=
  TagContract → ∀ a b x y : Value, Allowed a b x y →
    ∀ (s : Span) (op : Str), check_operands s op a b = Result.ok (.Ok ())

def Rejected : Prop :=
  TagContract → ∀ a b : Value, (¬∃ x y, Allowed a b x y) →
    ∀ (s : Span) (op : Str), check_operands s op a b = (do
      let e ← eval.failure.type_error s op
        (toStr "these operand types do not share an equality domain")
      Result.ok (.Err e))

def NumberResult : Prop :=
  TagContract → ∀ (s : Span) (op : Str) (x y : Number),
    check_operands s op (.Number x) (.Number y) = Result.ok (.Ok ()) ∧
    (NumberMagnitude.Contracts → (¬ (IsNarrow x ∧ IsNarrow y) → WideReads) →
      scalar_identical (.Number x) (.Number y) =
        Result.ok (decide (expectedSign (stored x).1 (stored y).1 = 0)))

def NullResult : Prop :=
  ∀ (s : Span) (op : Str) (v : Value),
    check_operands s op .Null v = Result.ok (.Ok ()) ∧
    check_operands s op v .Null = Result.ok (.Ok ()) ∧
    scalar_identical .Null v = Result.ok (DecimalOrderSpec.isNull v) ∧
    scalar_identical v .Null = Result.ok (DecimalOrderSpec.isNull v)

end Feelite.EqualityOperandSpec
