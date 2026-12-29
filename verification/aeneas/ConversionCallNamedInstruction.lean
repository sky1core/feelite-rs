import ConversionCallNamedFacts

open Aeneas Aeneas.Std

namespace Feelite.CallInstructions

open CallLowering (namedInfo named_units named_admission)
open OperandCall.value (Value)
open PowerBudgetExtract (Polls)
open PowerBudgetExtract.eval.state (Evaluation)
open LinearStringNamedExtract.eval (finish_conversion)
open LinearStringNamedExtract.eval.linear (LinearProgram Site)
open LinearStringNamedExtract.eval.source_eval (Machine step call)
open LinearStringNamedExtract.eval.state (StepBudget)

noncomputable section

theorem step_conversion_named {poll : Polls} {program : LinearProgram} {machine : Machine} {site : Site}
    (rangeClone : RangeCloned)
    (state : Evaluation) (budget : StepBudget) (next : U32)
    (window : core.ops.range.Range Usize) (values : Slice Value)
    (atPc : At program machine.pc (.Call 0#u32 1#u32 0#u32) site)
    (target : Index program.calls 0#u32 = .ok ⟨.Conversion .String, 1#u32, some namedInfo⟩)
    (args : ArgumentWindow machine 1#u32 1#u32 window values)
    (advance : (machine.pc + 1#u32 : Result U32) = .ok next)
    (operation : site.operation.text program = .ok (toStr "string"))
    (placement : ({ machine with pc := next } : Machine).place_named window.start namedInfo =
      .ok { machine with pc := next }) :
    step.observed poll state program machine budget =
      guarded (poll := poll) state program machine site budget (fun m b =>
        callOutcome m window 0#u32 b (finish_conversion state .String values site.span)) := by
  simp only [step.observed, lift, Std.bind_ok, atPc.code, atPc.source, guarded]
  apply congrArg (Std.bind (StepBudget.spend_step.observed poll machine.pc budget state.context))
  funext ⟨reply, b⟩
  cases reply with
  | Err refusal => rfl
  | Ok admitted =>
    cases admitted
    have endAt : (window.start + namedInfo.parameters : Result Usize) = .ok window.«end» := by
      have cast : UScalar.cast .Usize 1#u32 = namedInfo.parameters := by
        apply UScalar.eq_of_val_eq
        rw [U32.cast_Usize_val_eq]
        change (1#u32).val = (1#usize).val
        scalar_tac
      rw [← cast]
      exact args.stop
    simp only [advance, target, Std.bind_ok, call, lift, args.start, endAt, rangeClone.result,
      operation, LinearStringNamedExtract.eval.data_units, named_units,
      LinearStringNamedExtract.eval.account_data, named_admission, core.result.Result.Insts.CoreOpsTry.branch,
      placement, args.read, callOutcome, Std.uncurry_apply_pair, Std.bind_assoc]
    apply congrArg (Std.bind (finish_conversion state .String values site.span))
    funext ⟨result, nextState⟩
    rcases window with ⟨start, stop⟩
    cases result <;> simp [
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      clearArguments, writeOutcome, Std.bind_assoc, core.convert.FromSame.from]
    apply congrArg (Std.bind (alloc.vec.Vec.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Value) machine.registers ⟨start, stop⟩))
    funext ⟨items, put⟩
    simp only [Std.uncurry_apply_pair, Std.bind_assoc, Std.bind_ok]

end
end Feelite.CallInstructions
