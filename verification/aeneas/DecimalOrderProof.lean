import DecimalOrderSign

namespace Feelite.DecimalOrder

open Aeneas Aeneas.Std
open feelite.eval (Ordered OrderedComparison eval_ordering)
open feelite.number (Number)
open DecimalOrderSpec
open feelite.value (Value)

private theorem new_null (span : feelite.diagnostic.Span) (operation : Str) (v : Value)
    (ranked : Ranked v) :
    Ordered.new span operation .Null v = Result.ok (.Ok .OneNull) ∧
    Ordered.new span operation v .Null = Result.ok (.Ok .OneNull) := by
  cases v <;> first | exact ⟨rfl, rfl⟩ | exact ranked.elim

private theorem new_nulls (span : feelite.diagnostic.Span) (operation : Str) :
    Ordered.new span operation .Null .Null = Result.ok (.Ok .BothNull) := rfl

private theorem new_number (span : feelite.diagnostic.Span) (operation : Str) (x y : Number) :
    Ordered.new span operation (.Number x) (.Number y) = Result.ok (.Ok (.Number x y)) := by
  rfl

theorem null_ordering : NullOrdering := by
  intro state span op
  constructor
  · intro v ranked
    cases op <;> simp only [eval_ordering, feelite.syntax.ast.Op.text, bind_ok,
      (new_null span _ v ranked).1, (new_null span _ v ranked).2,
      core.result.Result.Insts.CoreOpsTry.branch, Ordered.compare, and_self]
  · cases op <;> simp only [eval_ordering, feelite.syntax.ast.Op.text, bind_ok, new_nulls,
      core.result.Result.Insts.CoreOpsTry.branch, Ordered.compare, bothNull]

theorem null_equality : NullEquality := by
  intro v
  cases v <;> simp only [feelite.eval.builtin_collection_equal.scalar_identical,
    feelite.eval.builtin_collection_equal.scalar_order, bind_ok, isNull, and_self]

private theorem numeric_path (state : eval.state.Evaluation) (span : feelite.diagnostic.Span)
    (op : OrderedComparison) (x y : Number) :
    eval_ordering state span op (.Number x) (.Number y) = (do
      let v ← Ordered.compare (.Number x y) op
      Result.ok (.Ok v, state)) := by
  cases op <;> simp only [eval_ordering, feelite.syntax.ast.Op.text, bind_ok, new_number,
    core.result.Result.Insts.CoreOpsTry.branch]

theorem ordering_result : OrderingResult := by
  intro h state span op x y reads
  simp only [numeric_path, ordered_number h op x y reads, bind_ok]

#print axioms feelite.eval.eval_ordering
#print axioms feelite.eval.builtin_collection_equal.scalar_identical
#print axioms feelite.core.cmp.Ordering.is_le
#print axioms feelite.core.cmp.Ordering.is_ge
#print axioms feelite.comparison.compare_strings
#print axioms feelite.core.cmp.Ordering.is_lt
#print axioms feelite.core.cmp.Ordering.is_gt
#print axioms null_ordering
#print axioms null_equality
#print axioms ordering_result
#print axioms number_order
#print axioms scalar_equality

end Feelite.DecimalOrder
