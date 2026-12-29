import StringCallInstructions

open Aeneas Aeneas.Std

namespace Feelite.CallInstructions

open OperandCall.value (Value)
open OutcomeCall.«syntax».ast (Conversion)
open PowerBudgetExtract.eval.state (Evaluation)
open LinearStringExtract.eval (finish_conversion)
open LinearStringExtract.eval.linear (LinearProgram Site)
open LinearStringExtract.eval.source_eval (Machine step call)
open LinearStringExtract.eval.state (StepBudget)

noncomputable section

theorem step_conversion {program : LinearProgram} {machine : Machine} {site : Site} {op : Str}
    (rangeClone : RangeCloned)
    (state : Evaluation) (budget : StepBudget) (dest first id count : U32)
    (conversion : Conversion) (window : core.ops.range.Range Usize) (values : Slice Value)
    (atPc : At program machine.pc (.Call dest first id) site)
    (target : Index program.calls id = .ok ⟨.Conversion conversion, count, none⟩)
    (operation : site.operation.text program = .ok op)
    (args : ArgumentWindow machine first count window values) :
    step state program machine budget =
      guarded state program machine site budget (fun m b =>
        callOutcome m window dest b (finish_conversion state conversion values site.span)) := by
  simp only [step, lift, Std.bind_ok, atPc.code, atPc.source, guarded]
  apply congrArg (Std.bind (StepBudget.spend_step budget state.context))
  funext ⟨reply, b⟩
  cases reply with
  | Err refusal => rfl
  | Ok admitted =>
    cases admitted
    apply congrArg (Std.bind (machine.pc + 1#u32 : Result U32))
    funext pc
    simp only [target, Std.bind_ok, call, lift, args.start, args.stop, rangeClone.result,
      args.read, operation, callOutcome, Std.bind_assoc]
    apply congrArg (Std.bind (finish_conversion state conversion values site.span))
    funext ⟨result, next⟩
    rcases window with ⟨start, stop⟩
    cases result <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      clearArguments, writeOutcome, Std.bind_assoc, core.convert.FromSame.from]
    apply congrArg (Std.bind (alloc.vec.Vec.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Value) machine.registers ⟨start, stop⟩))
    funext ⟨items, put⟩
    simp only [Std.uncurry_apply_pair, Std.bind_assoc, Std.bind_ok]

end
end Feelite.CallInstructions
