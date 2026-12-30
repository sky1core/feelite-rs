import CallInstructions

open Aeneas Aeneas.Std

namespace Feelite.CallInstructions

open OperandCall.value (Value)
open OutcomeCall.«syntax».names (Builtin)
open PowerBudgetExtract.eval.state (Evaluation)
open LinearScalarExtract.eval (eval_builtin_values)
open LinearScalarExtract.eval.linear (LinearProgram Site)
open LinearScalarExtract.eval.source_eval (Machine step call argument_kinds)
open LinearScalarExtract.eval.state (StepBudget)

noncomputable section

structure AsRefNone : Prop where
  result : LinearScalarExtract.core.option.Option.as_ref
    (none : Option OutcomeCall.syntax.ast.NamedArguments) = .ok none

theorem step_builtin {program : LinearProgram} {machine : Machine} {site : Site}
    (rangeClone : RangeCloned) (asRef : AsRefNone)
    (state : Evaluation) (budget : StepBudget) (dest first id count : U32)
    (builtin : Builtin) (op : Str) (window : core.ops.range.Range Usize) (values : Slice Value)
    (atPc : At program machine.pc (.Call dest first id) site)
    (target : Index program.calls id = .ok ⟨.Builtin builtin, count, none⟩)
    (operation : site.operation.text program = .ok op)
    (args : ArgumentWindow machine first count window values) :
    step state program machine budget =
      guarded state program machine site budget (fun m b =>
        callOutcome m window dest b (do
          let kinds ← argument_kinds values
          eval_builtin_values state site.span builtin op ⟨values, kinds, none⟩)) := by
  simp only [step, lift, Std.bind_ok, atPc.code, atPc.source, guarded]
  apply congrArg (Std.bind (StepBudget.spend_step budget state.context))
  funext ⟨reply, b⟩
  cases reply with
  | Err refusal => rfl
  | Ok admitted =>
    cases admitted
    apply congrArg (Std.bind (machine.pc + 1#u32 : Result U32))
    funext pc
    simp only [target, Std.bind_ok, call, lift,
      args.start, args.stop, rangeClone.result, args.read, operation, asRef.result, core.option.Option.map_none,
      callOutcome, Std.bind_assoc]
    apply congrArg (Std.bind (argument_kinds values))
    funext kinds
    apply congrArg (Std.bind (eval_builtin_values state site.span builtin op ⟨values, kinds, none⟩))
    funext ⟨result, next⟩
    rcases window with ⟨start, stop⟩
    cases result <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      clearArguments, writeOutcome, Std.bind_assoc, core.convert.FromSame.from]
    rename_i value
    apply congrArg (Std.bind (alloc.vec.Vec.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Value) machine.registers ⟨start, stop⟩))
    funext ⟨items, put⟩
    simp only [Std.uncurry_apply_pair, Std.bind_assoc, Std.bind_ok]

theorem step_negate {program : LinearProgram} {machine : Machine} {site : Site}
    (state : Evaluation) (budget : StepBudget)
    (dest : U32) (operand : LinearScalarExtract.eval.linear.Operand)
    (atPc : At program machine.pc (.Negate dest operand) site) :
    step state program machine budget =
      guarded state program machine site budget (fun m b => do
        let (value, m') ← m.read program operand
        let (result, slots) ← LinearScalarExtract.eval.finish_negate state.wide_slots site.span value
        writeOutcome { state with wide_slots := slots } m' dest b result) := by
  simp only [step, lift, Std.bind_ok, atPc.code, atPc.source, guarded]
  apply congrArg (Std.bind (StepBudget.spend_step budget state.context))
  funext ⟨reply, b⟩
  cases reply with
  | Err refusal => rfl
  | Ok admitted =>
    cases admitted
    apply congrArg (Std.bind (machine.pc + 1#u32 : Result U32))
    funext pc
    apply congrArg (Std.bind (Machine.read { machine with pc } program operand))
    funext ⟨value, read⟩
    apply congrArg (Std.bind (LinearScalarExtract.eval.finish_negate state.wide_slots site.span value))
    funext ⟨result, slots⟩
    cases result <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, writeOutcome]

end
end Feelite.CallInstructions
