import IntervalInstructions

namespace Feelite.IntervalList

open Aeneas Aeneas.Std
open OperandCall.value (Value ValueLayout)
open feelite.diagnostic (Span)
open PowerBudgetExtract.eval.state (Evaluation)
open LinearIntervalExtract.eval.state.Evaluation (spend_memory list_from)
open LinearIntervalExtract.eval.builtin_collection (ListBuilder)
open LinearIntervalExtract.eval.linear (IterationSite)
open LinearIntervalExtract.eval.source_eval (Iteration open_iteration endpoint_number)
open LinearIntervalExtract.iteration (Cursor)
open LinearIntervalExtract.iteration.iteration_output (Size)
open IntervalInstructions (Failure)

noncomputable section

theorem initial (layout : ValueLayout)
    (empty : LinearIntervalExtract.value.ValueLayout.empty = .ok layout) :
    ∃ output, ListBuilder.new = .ok output ∧ output.values.val = [] ∧
      output.logical_size.layout = layout := by
  simp only [ListBuilder.new, Size.new, empty, Std.bind_ok]
  exact ⟨_, rfl, rfl, rfl⟩

theorem open_numbers (site : IterationSite) (last : Span) (operation : Str)
    (a b : feelite.number.Number) (kind : site.kind = .For) :
    open_iteration site operation (.Number a) (some (last, .Number b)) = (do
      let left ← LinearIntervalExtract.eval.iteration_endpoint site.source operation a
      match left with
      | .Err e => .ok (.Err e)
      | .Ok lo =>
        let right ← LinearIntervalExtract.eval.iteration_endpoint last operation b
        match right with
        | .Err e => .ok (.Err e)
        | .Ok hi =>
          if lo > hi then
            let failure ← LinearIntervalExtract.eval.failure.subset_stop last operation
              (toStr "an iteration interval must be ascending")
            .ok (.Err failure)
          else
            let lb ← ListBuilder.new
            .ok (.Ok (some ⟨.Inclusive lo hi, .List lb⟩))) := by
  simp only [open_iteration, endpoint_number, Std.uncurry_apply_pair, Std.bind_ok, kind, Cursor.inclusive,
    core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.map,
    open_iteration.closure.Insts.CoreOpsFunctionFnOnceTupleNumberResultI64EvaluationFailure.call_once,
    open_iteration.closure_1.Insts.CoreOpsFunctionFnOnceTupleNumberResultI64EvaluationFailure.call_once,
    LinearIntervalExtract.core.option.OptionResult.transpose, bind_tc_eq, Std.bind_assoc]
  congr 1
  funext left
  cases left with
  | Err e =>
    simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
  | Ok lo =>
    simp only [Std.bind_ok]
    congr 1
    funext right
    cases right with
    | Err e =>
      simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
    | Ok hi => simp only [Std.bind_ok]


theorem open_ascending (point : IterationSite) (last : Span) (operation : Str)
    (a b : feelite.number.Number) (lo hi : I64) (out : ListBuilder)
    (kind : point.kind = .For)
    (left : LinearIntervalExtract.eval.iteration_endpoint point.source operation a = .ok (.Ok lo))
    (right : LinearIntervalExtract.eval.iteration_endpoint last operation b = .ok (.Ok hi))
    (ascending : lo.val ≤ hi.val) (empty : ListBuilder.new = .ok out) :
    open_iteration point operation (.Number a) (some (last, .Number b)) =
      .ok (.Ok (some ⟨.Inclusive lo hi, .List out⟩)) := by
  have order : ¬ lo > hi := not_lt.mpr ascending
  simp only [open_numbers point last operation a b kind, left, right, Std.bind_ok, ite_eq_right order, empty]

theorem record (s charged : Evaluation) (row : Iteration) (out : ListBuilder) (span : Span) (v : Value)
    (size : Size) (values : alloc.vec.Vec Value) (bytes : Usize)
    (kind : row.result = .List out)
    (checked : out.logical_size.check_value v = .ok (.Ok (), size))
    (width : LinearIntervalExtract.core.mem.size_of Value = .ok bytes)
    (memory : spend_memory s span (toStr "for") bytes = .ok (.Ok (), charged))
    (inserted : alloc.vec.Vec.push out.values v = .ok values) :
    row.record s span v = .ok (.Ok false, {row with result := .List ⟨values, size⟩}, charged) := by
  simp only [Iteration.record, kind, ListBuilder.push, checked, width, memory, inserted,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Std.uncurry_apply_pair]

theorem record_depth_refused (s : Evaluation) (row : Iteration) (out : ListBuilder) (span : Span)
    (v : Value) (size : Size) (limit : LinearIntervalExtract.value.DepthLimit) (failure : Failure)
    (kind : row.result = .List out)
    (checked : out.logical_size.check_value v = .ok (.Err limit, size))
    (diagnostic : LinearIntervalExtract.eval.collection_depth_limit span (toStr "for") = .ok failure) :
    row.record s span v = .ok (.Err failure, {row with result := .List ⟨out.values, size⟩}, s) := by
  simp only [Iteration.record, kind, ListBuilder.push, checked, core.result.Result.map_err,
    ListBuilder.push.closure.Insts.CoreOpsFunctionFnOnceTupleDepthLimitEvaluationFailure.call_once,
    diagnostic, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Std.uncurry_apply_pair,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
    bind_tc_ok]

theorem record_memory_refused (s refused : Evaluation) (row : Iteration) (out : ListBuilder)
    (span : Span) (v : Value) (size : Size) (bytes : Usize) (failure : Failure)
    (kind : row.result = .List out)
    (checked : out.logical_size.check_value v = .ok (.Ok (), size))
    (width : LinearIntervalExtract.core.mem.size_of Value = .ok bytes)
    (memory : spend_memory s span (toStr "for") bytes = .ok (.Err failure, refused)) :
    row.record s span v =
      .ok (.Err failure, {row with result := .List ⟨out.values, size⟩}, refused) := by
  simp only [Iteration.record, kind, ListBuilder.push, checked, width, memory, core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Std.uncurry_apply_pair,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
    bind_tc_ok]

theorem finish (s : Evaluation) (row : Iteration) (out : ListBuilder) (span : Span)
    (kind : row.result = .List out) :
    row.finish s span =
      list_from ListBuilder.finish.closure.Insts.CoreOpsFunctionFnOnceTuplePairVecValueValueLayout
        s span (toStr "for") 0#usize (out.values, out.logical_size) := by
  simp only [Iteration.finish, kind, ListBuilder.finish]

end
end Feelite.IntervalList
