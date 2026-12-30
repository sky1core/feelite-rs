import NumericOrder.Funs
import NumberCompareTarget
import NumberContractDefinitions

namespace Feelite.DecimalOrderSpec

open Aeneas Aeneas.Std
open feelite.value (Value)
open feelite.eval (OrderedComparison eval_ordering)
open feelite.eval.builtin_collection_equal (scalar_identical)
open feelite.number (Number)
open NumberCompareTarget (expectedSign numeratorAt)
open OrderRestatementView

def relation : OrderedComparison → ExactComparisonSpec.Operator
  | .Less => .lt
  | .LessOrEqual => .le
  | .Greater => .gt
  | .GreaterOrEqual => .ge

def compareSign (op : ExactComparisonSpec.Operator) (s : Int) : Bool :=
  match op with
  | .lt => decide (s < 0)
  | .le => decide (s ≤ 0)
  | .gt => decide (s > 0)
  | .ge => decide (s ≥ 0)
  | .eq => decide (s = 0)
  | .ne => decide (s ≠ 0)

def ReturnsOrdering (state : eval.state.Evaluation)
    (run : Result (core.result.Result Value feelite.eval.failure.EvaluationFailure × eval.state.Evaluation))
    (expected : Value) : Prop :=
  run = .ok (.Ok expected, state)

def OrderingResult : Prop :=
  NumberMagnitude.Contracts →
  ∀ (state : eval.state.Evaluation) (span : feelite.diagnostic.Span)
    (op : OrderedComparison) (x y : Number), (¬ (IsNarrow x ∧ IsNarrow y) → WideReads) →
    eval_ordering state span op (.Number x) (.Number y) =
      Result.ok (.Ok (.Boolean (compareSign (relation op) (expectedSign (stored x).1 (stored y).1))), state)

def Ranked : Value → Prop
  | .Number _ | .String _ => True
  | _ => False

/-- `a <= b` is `a < b or a = b`: two nulls have no order and are equal. -/
def bothNull : OrderedComparison → Value
  | .Less | .Greater => .Null
  | .LessOrEqual | .GreaterOrEqual => .Boolean true

def NullOrdering : Prop :=
  ∀ (state : eval.state.Evaluation) (span : feelite.diagnostic.Span) (op : OrderedComparison),
    (∀ v : Value, Ranked v →
      eval_ordering state span op .Null v = Result.ok (.Ok .Null, state) ∧
      eval_ordering state span op v .Null = Result.ok (.Ok .Null, state)) ∧
    eval_ordering state span op .Null .Null = Result.ok (.Ok (bothNull op), state)

def NumberOrder : Prop :=
  NumberMagnitude.Contracts → ∀ (x y : Number), (¬ (IsNarrow x ∧ IsNarrow y) → WideReads) →
    let a := (stored x).1
    let b := (stored y).1
    let q := min a.exponent.val b.exponent.val
    feelite.eval.builtin_collection_equal.scalar_order (.Number x) (.Number y) =
      .ok (some (compare (numeratorAt q a) (numeratorAt q b)))

def ScalarEquality : Prop :=
  NumberMagnitude.Contracts → ∀ (x y : Number), (¬ (IsNarrow x ∧ IsNarrow y) → WideReads) →
    scalar_identical (.Number x) (.Number y) =
      Result.ok (decide (expectedSign (stored x).1 (stored y).1 = 0))

def isNull : Value → Bool
  | .Null => true
  | _ => false

def NullEquality : Prop :=
  ∀ v : Value,
    scalar_identical .Null v = Result.ok (isNull v) ∧
    scalar_identical v .Null = Result.ok (isNull v)

end Feelite.DecimalOrderSpec
