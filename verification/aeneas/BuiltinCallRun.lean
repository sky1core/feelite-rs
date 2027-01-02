import BuiltinCallInstruction
import CallExecution
import CallLowering

open Aeneas Aeneas.Std

namespace Feelite.CallExecution

open CallInstructions
open CallLowering
open OperandCall.value (Value)
open OutcomeCall.«syntax».ast (Expr NamedArguments)
open OutcomeCall.«syntax».names (Builtin)
open PowerBudgetExtract.eval.state (Evaluation)
open LinearScalarExtract.eval (eval_builtin_values)
open LinearScalarExtract.eval.state (StepBudget)
open LinearScalarExtract.eval.linear (LinearProgram Site)
open LinearScalarExtract.eval.source_eval (step evaluate argument_kinds argument_kinds_loop)

set_option allowUnsafeReducibility true in
attribute [local reducible] OperandCall.value.Kinds

noncomputable section

private theorem numeric_bit :
    LinearScalarExtract.value.Kinds.of .Number = .ok 4#u8 := by
  have tag : read_discriminant LinearScalarExtract.value.ValueKind.Number = 2#isize := rfl
  have cast : IScalar.hcast .U8 2#isize = 2#u8 := by
    apply UScalar.eq_of_val_eq
    rw [IScalar.hcast_val_eq]
    scalar_tac
  obtain ⟨value, run, _, bits⟩ := NumberInputs.checked (U8.ShiftLeft_spec 1#u8 2#u8 (by decide))
  simp only [LinearScalarExtract.value.Kinds.of, tag, lift, cast, Std.bind_ok, run]
  exact congrArg Result.ok ((U8.eq_equiv_bv_eq _ _).mpr (bits.trans rfl))

private theorem join_empty :
    LinearScalarExtract.value.Kinds.union 0#u8 4#u8 = .ok 4#u8 := by
  simp only [LinearScalarExtract.value.Kinds.union, lift, Std.bind_ok]
  congr 1

private theorem join_number :
    LinearScalarExtract.value.Kinds.union 4#u8 4#u8 = .ok 4#u8 := by
  simp only [LinearScalarExtract.value.Kinds.union, lift, Std.bind_ok]
  congr 1

theorem numeric_kind (number : feelite.number.Number) :
    argument_kinds (oneArgument (.Number number)) = .ok 4#u8 := by
  simp only [argument_kinds, LinearScalarExtract.value.Kinds.EMPTY,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, Std.bind_ok]
  erw [argument_kinds_loop.eq_def]
  have nextItem : core.slice.iter.IteratorSliceIter.next ⟨oneArgument (.Number number), 0⟩ =
      .ok (some (.Number number), ⟨oneArgument (.Number number), 1⟩) := rfl
  simp only [nextItem, Std.bind_ok, Std.uncurry_apply_pair]
  simp only [LinearScalarExtract.value.Value.kind, numeric_bit, join_empty, Std.bind_ok]
  erw [argument_kinds_loop.eq_def]
  have exhausted : core.slice.iter.IteratorSliceIter.next ⟨oneArgument (.Number number), 1⟩ =
      .ok (none, ⟨oneArgument (.Number number), 1⟩) := rfl
  simp only [exhausted, Std.bind_ok, Std.uncurry_apply_pair]

theorem numeric_pair_kind (left right : feelite.number.Number) :
    argument_kinds (twoArguments (.Number left) (.Number right)) = .ok 4#u8 := by
  simp only [argument_kinds, LinearScalarExtract.value.Kinds.EMPTY,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, Std.bind_ok]
  let args := twoArguments (.Number left) (.Number right)
  change argument_kinds_loop ⟨args, 0⟩ 0#u8 = .ok 4#u8
  erw [argument_kinds_loop.eq_def]
  have readLeft : core.slice.iter.IteratorSliceIter.next ⟨args, 0⟩ =
      .ok (some (.Number left), ⟨args, 1⟩) := rfl
  simp only [readLeft, Std.bind_ok, Std.uncurry_apply_pair, LinearScalarExtract.value.Value.kind, numeric_bit, join_empty]
  erw [argument_kinds_loop.eq_def]
  have readRight : core.slice.iter.IteratorSliceIter.next ⟨args, 1⟩ =
      .ok (some (.Number right), ⟨args, 2⟩) := rfl
  simp only [readRight, Std.bind_ok, Std.uncurry_apply_pair, LinearScalarExtract.value.Value.kind, numeric_bit, join_number]
  erw [argument_kinds_loop.eq_def]
  have exhausted : core.slice.iter.IteratorSliceIter.next ⟨args, 2⟩ =
      .ok (none, ⟨args, 2⟩) := rfl
  simp only [exhausted, Std.bind_ok, Std.uncurry_apply_pair]

theorem run_builtin_one (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) (lib : Library)
    (root child : Expr) (fn : Builtin) (a : feelite.number.Number)
    (kind : root.kind = .Builtin fn (unaryArgs child)) (arg : child.kind = .Number a)
    (s t : Evaluation) (steps : Usize) (b₁ b₂ : StepBudget)
    (outcome : core.result.Result Value feelite.eval.failure.EvaluationFailure)
    (guard₁ : StepBudget.spend_step ⟨steps⟩ s.context = .ok (.Ok (), b₁))
    (guard₂ : StepBudget.spend_step b₁ s.context = .ok (.Ok (), b₂))
    (body : eval_builtin_values s root.span fn (builtinName fn) ⟨oneArgument (.Number a), 4#u8, none⟩ =
      .ok (outcome, t)) :
    (do let program ← LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩; evaluate.answer s program steps) = .ok (outcome, t) := by
  rw [lower_builtin_one borrowed cloned lib root child fn a kind arg]
  simp only [bind_tc_ok]
  let program := builtinOne root child fn (.Number a)
  have load : At program 0#u32 (.Copy 1#u32 (.Constant 0#u32)) (site child) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have halt : At program 2#u32 (.Finish 0#u32) (builtinSite root fn) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have argAt : Index program.constants 0#u32 = .ok (.Number a) := index_vector _ _ rfl rfl
  have copyArg : LinearScalarExtract.value.Value.Insts.CoreCloneClone.clone (.Number a) = .ok (.Number a) := by
    simp only [LinearScalarExtract.value.Value.Insts.CoreCloneClone.clone, copy lib, Std.bind_ok]
  apply run_one (callSite := (builtinSite root fn)) rfl load halt argAt copyArg guard₁ guard₂
  have callAt : At program 1#u32 (.Call 0#u32 1#u32 0#u32) (builtinSite root fn) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have entry : Index program.calls 0#u32 = .ok ⟨.Builtin fn, 1#u32, none⟩ :=
    index_vector _ _ rfl rfl
  have stepCall := step_builtin rangeClone asRef s b₁ 0#u32 1#u32 0#u32 1#u32 fn (builtinName fn)
    oneWindow (oneArgument (.Number a)) callAt entry (by rfl) (single_window 1#u32 .Null (.Number a))

  have boundary : Std.bind (argument_kinds (oneArgument (.Number a))) (fun mask =>
    eval_builtin_values s root.span fn (builtinName fn) ⟨oneArgument (.Number a), mask, none⟩) =
      .ok (outcome, t) := by
    erw [numeric_kind, Std.bind_ok]
    exact body
  erw [boundary] at stepCall
  exact stepCall

theorem run_builtin_two (borrowed : CallLowering.BorrowedNone) (cloned : CallLowering.ClonedNone)
    (rangeClone : CallInstructions.RangeCloned) (asRef : CallInstructions.AsRefNone) (lib : Library)
    (root left right : Expr) (fn : Builtin) (a b : feelite.number.Number)
    (kind : root.kind = .Builtin fn (binaryArgs left right))
    (lhs : left.kind = .Number a) (rhs : right.kind = .Number b)
    (s t : Evaluation) (steps : Usize) (b₁ b₂ b₃ : StepBudget)
    (outcome : core.result.Result Value feelite.eval.failure.EvaluationFailure)
    (guard₁ : StepBudget.spend_step ⟨steps⟩ s.context = .ok (.Ok (), b₁))
    (guard₂ : StepBudget.spend_step b₁ s.context = .ok (.Ok (), b₂))
    (guard₃ : StepBudget.spend_step b₂ s.context = .ok (.Ok (), b₃))
    (body : eval_builtin_values s root.span fn (builtinName fn) ⟨twoArguments (.Number a) (.Number b), 4#u8, none⟩ =
      .ok (outcome, t)) :
    (do let program ← LinearProgram.lower ⟨root, alloc.vec.Vec.new _⟩; evaluate.answer s program steps) = .ok (outcome, t) := by
  rw [lower_builtin_two borrowed cloned lib root left right fn a b kind lhs rhs]
  simp only [bind_tc_ok]
  let program := builtinTwo root left right fn (.Number a) (.Number b)
  have load : At program 0#u32 (.Copy 1#u32 (.Constant 0#u32)) (site left) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have loadRight : At program 1#u32 (.Copy 2#u32 (.Constant 1#u32)) (site right) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have halt : At program 3#u32 (.Finish 0#u32) (builtinSite root fn) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have argLeft : Index program.constants 0#u32 = .ok (.Number a) := index_vector _ _ rfl rfl
  have argRight : Index program.constants 1#u32 = .ok (.Number b) := index_vector _ _ rfl rfl
  have copyArg (n : feelite.number.Number) :
      LinearScalarExtract.value.Value.Insts.CoreCloneClone.clone (.Number n) = .ok (.Number n) := by
    simp only [LinearScalarExtract.value.Value.Insts.CoreCloneClone.clone, copy lib, Std.bind_ok]
  apply run_two (callSite := (builtinSite root fn)) rfl load loadRight halt argLeft argRight (copyArg a) (copyArg b) guard₁ guard₂ guard₃
  have callAt : At program 2#u32 (.Call 0#u32 1#u32 0#u32) (builtinSite root fn) :=
    ⟨index_vector _ _ rfl rfl, index_vector _ _ rfl rfl⟩
  have entry : Index program.calls 0#u32 = .ok ⟨.Builtin fn, 2#u32, none⟩ :=
    index_vector _ _ rfl rfl
  have stepCall := step_builtin rangeClone asRef s b₂ 0#u32 1#u32 0#u32 2#u32 fn (builtinName fn)
    twoWindow (twoArguments (.Number a) (.Number b)) callAt entry (by rfl)
    (double_window 2#u32 .Null (.Number a) (.Number b))
  have boundary : Std.bind (argument_kinds (twoArguments (.Number a) (.Number b))) (fun mask =>
    eval_builtin_values s root.span fn (builtinName fn) ⟨twoArguments (.Number a) (.Number b), mask, none⟩) =
      .ok (outcome, t) := by
    erw [numeric_pair_kind, Std.bind_ok]
    exact body
  erw [boundary] at stepCall
  exact stepCall

end
end Feelite.CallExecution
