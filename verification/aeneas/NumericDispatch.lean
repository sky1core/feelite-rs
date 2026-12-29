import BinaryCalls
import CoreWorld.NumberComparison
import BoundarySpec

namespace Feelite.NumericDispatch

open Aeneas Aeneas.Std
open BoundarySpec (Number Span)
open OperandCall.value (Value)
open OperandCall.«syntax».ast (Op)
open PowerBudgetExtract.eval.state (Evaluation)
open BinaryExtract.eval (Ordered OrderedComparison operate_binary eval_ordering)
open feelite.Feelite

noncomputable section

def token : OrderedComparison → Op
  | .Less => .Lt
  | .LessOrEqual => .Le
  | .Greater => .Gt
  | .GreaterOrEqual => .Ge

def op : OrderedComparison → ExactComparisonSpec.Operator
  | .Less => .lt
  | .LessOrEqual => .le
  | .Greater => .gt
  | .GreaterOrEqual => .ge

def label : OrderedComparison → Str
  | .Less => toStr "<"
  | .LessOrEqual => toStr "<="
  | .Greater => toStr ">"
  | .GreaterOrEqual => toStr ">="

def Ranked : Value → Prop
  | .Number _ | .String _ => True
  | _ => False

def Mismatch : Value → Value → Prop
  | .Null, .Null | .Number _, .Number _ | .String _, .String _ => False
  | .Null, v | v, .Null => ¬ Ranked v
  | _, _ => True

/-- `a <= b` is `a < b or a = b`: two nulls have no order and are equal. -/
def bothNull : OrderedComparison → Value
  | .Less | .Greater => .Null
  | .LessOrEqual | .GreaterOrEqual => .Boolean true

def Checks.dispatch : Prop :=
  ∀ (s : Evaluation) (span : Span) (o : OrderedComparison) (a b : Value),
    operate_binary s span (token o) a b = eval_ordering s span o a b

def Checks.nulls : Prop :=
  ∀ (s : Evaluation) (span : Span) (o : OrderedComparison),
    (∀ v : Value, Ranked v →
      operate_binary s span (token o) .Null v = .ok (.Ok .Null, s) ∧
      operate_binary s span (token o) v .Null = .ok (.Ok .Null, s)) ∧
    operate_binary s span (token o) .Null .Null = .ok (.Ok (bothNull o), s)

def Checks.mismatch : Prop :=
  ∀ (s : Evaluation) (span : Span) (o : OrderedComparison) (a b : Value), Mismatch a b →
    operate_binary s span (token o) a b = (do
      let failure ← OperandCall.eval.failure.type_error span (label o)
        (toStr "ordering is defined only for matching ordered types")
      Result.ok (.Err failure, s))

theorem dispatch : Checks.dispatch := by
  intro s span o a b
  cases o <;> simp only [operate_binary, token, Op.text, Std.bind_ok]

theorem nulls : Checks.nulls := by
  intro s span o
  have both (tag : Str) : Ordered.new span tag .Null .Null = Result.ok (.Ok .BothNull) := rfl
  constructor
  · intro v ranked
    have one (tag : Str) : Ordered.new span tag .Null v = Result.ok (.Ok .OneNull) ∧
        Ordered.new span tag v .Null = Result.ok (.Ok .OneNull) := by
      cases v <;> first | exact ⟨rfl, rfl⟩ | exact ranked.elim
    rw [dispatch, dispatch]
    cases o <;> simp only [eval_ordering, Op.text, Std.bind_ok, (one _).1, (one _).2,
      core.result.Result.Insts.CoreOpsTry.branch, Ordered.compare, and_self]
  · rw [dispatch]
    cases o <;> simp only [eval_ordering, Op.text, Std.bind_ok, both, bothNull,
      core.result.Result.Insts.CoreOpsTry.branch, Ordered.compare]

theorem mismatch : Checks.mismatch := by
  intro s span o a b invalid
  have bad (tag : Str) : Ordered.new span tag a b = (do
      let failure ← OperandCall.eval.failure.type_error span tag
        (toStr "ordering is defined only for matching ordered types")
      Result.ok (.Err failure)) := by
    cases a <;> cases b <;> first | rfl | exact False.elim invalid | exact absurd trivial invalid
  rw [dispatch]
  cases o <;> simp only [eval_ordering, Op.text, label, Std.bind_ok, bad, Std.bind_assoc]
  all_goals
    apply congrArg
    funext e
    simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]

end
end Feelite.NumericDispatch
