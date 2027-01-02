import OrderingResult

namespace Feelite.OrderingEvaluation

open Aeneas Aeneas.Std
open BoundarySpec (Span Number Failure Outcome)
open OperandCall.value (Value)
open PowerBudgetExtract.eval.state (Evaluation)
open RestatementView (IsNarrow WideReads)

noncomputable section

open BinaryExtract.eval (OrderedComparison operate_binary)
open NumericDispatch (token label Mismatch Ranked)
open feelite.diagnostic (Diagnostic)

open feelite.Feelite.ExactComparisonPremiseModels (IntrinsicPremise FirstMutPremise IteratorCmpPremise
  ReferenceOrdPremise AbsDiffPremise RPositionPremise)

def HeadWrites : Prop :=
  FirstMutPremise.{0} feelite.core.slice.Slice.first_mut

abbrev LibraryCalls :=
  IntrinsicPremise feelite.core.num.U64.carrying_mul_add ∧
  HeadWrites ∧
  IteratorCmpPremise feelite.core.iter.traits.iterator.Iterator.cmp.default.{0,0,0,0} ∧
  ReferenceOrdPremise feelite.Shared0A.Insts.CoreCmpOrd.cmp.{0} ∧
  AbsDiffPremise feelite.core.num.I64.abs_diff ∧
  RPositionPremise feelite.Feelite.NumberMagnitude.extractedRPosition

theorem library (calls : LibraryCalls) : feelite.Feelite.NumberMagnitude.Contracts := by
  obtain ⟨mul, head, stream, word, diff, search⟩ := calls
  exact ⟨mul, head, stream, word, diff, search⟩

inductive Verdict where
  | truth (b : Bool)
  | null
  | problem (d : Diagnostic)
  | stopped
  | exhausted (d : Diagnostic)

def Verdict.inside : Verdict → Outcome Value
  | .truth b => .Ok (.Boolean b)
  | .null => .Ok .Null
  | .problem d => .Err (.SemanticStop d)
  | .stopped => .Err (.Runtime .Cancelled)
  | .exhausted d => .Err (.Failure d)

def bothNull : OrderedComparison → Verdict
  | .Less | .Greater => .null
  | .LessOrEqual | .GreaterOrEqual => .truth true

inductive Pair (span : Span) (o : OrderedComparison) : Value → Value → Verdict → Prop where
  | numbers (a b : Number) : Pair span o (.Number a) (.Number b)
      (.truth (NumericDispatch.comparesStored (NumericDispatch.op o) a b))
  | left (b : Value) (ranked : Ranked b) : Pair span o .Null b .null
  | right (a : Value) (ranked : Ranked a) : Pair span o a .Null .null
  | nulls : Pair span o .Null .Null (bothNull o)
  | mismatch (a b : Value) (bad : Mismatch a b) :
      Pair span o a b (.problem ⟨span, .Borrowed (toStr "TYPE_MISMATCH"), label o,
        toStr "ordering is defined only for matching ordered types", none, toStr ""⟩)

def ComparisonReads (a b : Value) : Prop :=
  match a, b with
  | .Number x, .Number y => IsNarrow x ∧ IsNarrow y ∨ WideReads
  | _, _ => True

theorem dispatch (calls : LibraryCalls) (text : PowerDiagnostics.Text)
    (s : Evaluation) {span : Span} {o : OrderedComparison} {a b : Value} {verdict : Verdict}
    (pair : Pair span o a b verdict) :
    ComparisonReads a b →
    operate_binary s span (token o) a b = .ok (verdict.inside, s) := by
  intro reads
  cases pair with
  | numbers x y =>
    change IsNarrow x ∧ IsNarrow y ∨ WideReads at reads
    have contracts := library calls
    exact NumericDispatch.exact contracts.intrinsic contracts.firstMut contracts.iteratorCmp
      contracts.referenceOrd contracts.absDiff s span o x y
      (reads.imp_right fun wide => ⟨wide, contracts.rPosition⟩)
  | left _ ranked => exact ((NumericDispatch.nulls s span o).1 _ ranked).1
  | right _ ranked => exact ((NumericDispatch.nulls s span o).1 _ ranked).2
  | nulls => cases o <;> exact (NumericDispatch.nulls s span _).2
  | mismatch a b bad => exact NumericDispatch.diagnostic text s span o a b bad

theorem spelling (o : OrderedComparison) : (token o).text = .ok (label o) := by
  cases o <;> rfl

end
end Feelite.OrderingEvaluation
