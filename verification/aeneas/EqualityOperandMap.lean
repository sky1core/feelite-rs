import EqualityOperandSpec

namespace Feelite.EqualityOperand

open Aeneas Aeneas.Std
open feelite.eval.builtin_collection_equal (check_operands)
open EqualityOperandSpec

theorem null_result : NullResult := by
  intro s op v
  cases v <;> simp only [check_operands, feelite.eval.builtin_collection_equal.scalar_identical,
    feelite.eval.builtin_collection_equal.scalar_order, DecimalOrderSpec.isNull, bind_ok,
    Bool.false_eq_true, ite_true, ite_false, and_self]

end Feelite.EqualityOperand
