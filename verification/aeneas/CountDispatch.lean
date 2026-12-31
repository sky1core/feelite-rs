import RestatementView
import CountBinding
import IntegerValues

namespace Feelite.CountDispatch

open Aeneas Aeneas.Std
open BoundarySpec (Failure Number Span)
open OperandCall.value (Collection Value)
open OutcomeCall.«syntax».names (Builtin)
open PowerBudgetExtract.eval.state (Evaluation)
open StackExtract.eval (eval_builtin_values)
open StackExtract.eval.builtin_binding (IntegerSlots)
open StackExtract.eval.builtin_list (evaluate)
open StackExtract.eval.builtin_collection (require_list require_list_collection)
open StackExtract.Tuple.Insts (CoreOpsFunctionFnOnceTupleShared0CollectionShared0Slice)
open CountBinding (args)
open PublicClassificationSpecIndependent (Publishable)

noncomputable section

def function : Builtin := .Regular (.Collection (.List .Count))

def rows (xs : Collection Value) := alloc.vec.Vec.deref xs.rows.val.rows

def correct (xs : Collection Value) (n : Number) : Prop :=
  RestatementView.value (RestatementView.stored n).1 = ((rows xs).val.length : ℚ) ∧ (RestatementView.stored n).2 = .Ok () ∧
    Publishable ((rows xs).val.length : ℚ)

structure Library : Prop where
  binding : CountBinding.Library
  backing : ∀ xs : Collection Value,
    BinaryExtract.alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global xs.rows =
      .ok xs.rows.val
  transpose : StackExtract.core.option.OptionResult.transpose
    (T := Option I64) (E := Failure) none = .ok (.Ok none)

private theorem slots (lib : Library) (span : Span) (op : Str) (xs : Collection Value) :
    IntegerSlots.bind span (.Collection (.List .Count)) op (args xs).values = .ok (.Ok ⟨none, none⟩) := by
  have length : (args xs).values.len = 1#usize := rfl
  have two : (args xs).values.len ≠ 2#usize := by rw [length]; decide
  have three : (args xs).values.len ≠ 3#usize := by rw [length]; decide
  have short : ¬ (args xs).values.len ≥ 2#usize := by rw [length]; decide
  simp only [IntegerSlots.bind, two, three, short, ↓reduceIte, Std.bind_ok, core.option.Option.map,
    IntegerSlots.bind.closure.Insts.CoreOpsFunctionFnTupleOptionShared2ValueResultOptionI64EvaluationFailure.call,
    core.result.Result.Insts.CoreOpsTry.branch, lib.transpose, Std.uncurry_apply_pair]

private theorem measured (lib : Library) (state : Evaluation) (span : Span) (op : Str) (xs : Collection Value)
    (n : Number) (h : OperandCall.eval.builtin_list.count (rows xs) = .ok (.Number n)) :
    evaluate state .Count op span (args xs).values none = .ok (.Ok (.Number n), state) := by
  have first : Slice.index_usize (args xs).values 0#usize = .ok (.List xs) := by
    obtain ⟨v, read, eq⟩ := NumberInputs.checked
      (Slice.index_usize_spec (args xs).values 0#usize (by exact Nat.lt_succ_self 0))
    rw [read, eq]
    rfl
  have view : StackExtract.value.Collection.as_slice xs = .ok (rows xs) := by
    simp only [StackExtract.value.Collection.as_slice, lib.backing xs, Std.bind_ok, rows]
  simp only [evaluate,
    evaluate.closure.Insts.CoreOpsFunctionFnTupleResultShared4SliceValueEvaluationFailure.call,
    Std.uncurry_apply_pair, Std.bind_ok, first, require_list, require_list_collection,
    core.result.Result.map,
    CoreOpsFunctionFnOnceTupleShared0CollectionShared0Slice.call_once,
    view, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, h]

def Checks.run : Prop :=
  Library → ∀ (span : Span) (op : Str) (xs : Collection Value),
    ∃ n, correct xs n ∧ ∀ s : Evaluation,
      eval_builtin_values s span function op (args xs) = .ok (.Ok (.Number n), s)

theorem runNarrow (lib : Library) (span : Span) (op : Str) (xs : Collection Value) :
    ∃ n, correct xs n ∧ RestatementView.IsNarrow n ∧ ∀ s : Evaluation,
      eval_builtin_values s span function op (args xs) = .ok (.Ok (.Number n), s) := by
  obtain ⟨n, h, result⟩ := IntegerValues.count (rows xs)
  let word := UScalar.cast .U64 (Slice.len (rows xs))
  obtain ⟨m, parsed, narrow⟩ := NumberInputs.parsed_is_narrow
    (core.convert.num.FromU128U64.from word) 0#i32 false
  have body : OperandCall.eval.builtin_list.count (rows xs) = .ok (.Number m) := by
    simp only [OperandCall.eval.builtin_list.count, feelite.number.Number.from_u64, lift, Std.bind_ok]
    change Std.bind (feelite.number.Number.from_parsed_literal
      (core.convert.num.FromU128U64.from word) 0#i32 false) _ = _
    rw [parsed, Std.bind_ok]
  have same := Value.Number.inj (Result.ok_injective (body.symm.trans h))
  refine ⟨n, result, same ▸ narrow, fun s => ?_⟩
  have valid := CountBinding.valid lib.binding span op xs
  simp only [function, eval_builtin_values, valid, Std.bind_ok, slots lib,
    core.result.Result.Insts.CoreOpsTry.branch, measured lib s span op xs n h]

theorem run : Checks.run := by
  intro lib span op xs
  obtain ⟨n, correct, _, run⟩ := runNarrow lib span op xs
  exact ⟨n, correct, run⟩

end
end Feelite.CountDispatch

#print axioms Feelite.CountDispatch.run
