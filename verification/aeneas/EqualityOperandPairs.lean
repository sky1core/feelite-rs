import EqualityOperandSpec

namespace Feelite.EqualityOperand

open Aeneas Aeneas.Std
open feelite.value (Value)
open feelite.diagnostic (Span)
open feelite.eval.builtin_collection_equal (check_operands)
open EqualityOperandSpec

local instance (a b : Value) : Decidable (direct a b) := by
  unfold direct
  infer_instance

theorem check_domain (h : TagContract) (s : Span) (op : Str) (a b : Value) :
    check_operands s op a b =
      if direct a b then Result.ok (core.result.Result.Ok ()) else (do
        let e ← eval.failure.type_error s op
          (toStr "these operand types do not share an equality domain")
        Result.ok (core.result.Result.Err e)) := by
  unfold TagContract Tags at h
  have tagged := congrArg (fun checked => checked >>= fun same =>
    if same then Result.ok (core.result.Result.Ok ()) else (do
      let e ← eval.failure.type_error s op
        (toStr "these operand types do not share an equality domain")
      Result.ok (core.result.Result.Err e))) (h a b)
  simp only [Std.bind_tc_eq, Std.bind_assoc, bind_ok] at tagged
  cases a <;> cases b <;>
    simp only [check_operands, direct, kind, bind_ok, Bool.false_eq_true,
      ite_true, ite_false, true_or] at tagged ⊢ <;> first | rfl | exact tagged

theorem direct_pair (h : TagContract) (s : Span) (op : Str) (a b : Value) (hd : direct a b) :
    check_operands s op a b = Result.ok (.Ok ()) := by
  rw [check_domain h, ite_eq_left hd]

end Feelite.EqualityOperand
