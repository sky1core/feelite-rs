import IntervalInstructions

namespace Feelite.IntervalList

open Aeneas Aeneas.Std
open OperandCall.value (Value ValueLayout)
open feelite.diagnostic (Span)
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
  simp only [ListBuilder.new, ListBuilder.with_capacity, Size.new, empty, Std.bind_ok]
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
            .ok (.Ok ⟨.Inclusive lo hi, .List lb⟩)) := by
  unfold open_iteration
  simp only [endpoint_number, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch, kind, Cursor.inclusive]
  conv =>
    lhs
    change Std.bind (endpoint_number last operation (.Number b)) _
    rw [show endpoint_number last operation (.Number b) = .ok (.Ok b) from rfl, Std.bind_ok]
  simp only [Std.bind_ok]
  congr 1
  funext left
  cases left with
  | Err e =>
    dsimp only
    simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
  | Ok lo =>
    dsimp only
    simp only [Std.bind_ok]
    congr 1
    funext right
    cases right with
    | Err e =>
      dsimp only
      simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
    | Ok hi =>
      dsimp only
      simp only [Std.bind_ok]

theorem open_ascending (point : IterationSite) (last : Span) (operation : Str)
    (a b : feelite.number.Number) (lo hi : I64) (out : ListBuilder)
    (kind : point.kind = .For)
    (left : LinearIntervalExtract.eval.iteration_endpoint point.source operation a = .ok (.Ok lo))
    (right : LinearIntervalExtract.eval.iteration_endpoint last operation b = .ok (.Ok hi))
    (ascending : lo.val ≤ hi.val) (empty : ListBuilder.new = .ok out) :
    open_iteration point operation (.Number a) (some (last, .Number b)) =
      .ok (.Ok ⟨.Inclusive lo hi, .List out⟩) := by
  have order : ¬ lo > hi := not_lt.mpr ascending
  simp only [open_numbers point last operation a b kind, left, right, Std.bind_ok, ite_eq_right order, empty]

theorem record (row : Iteration) (out : ListBuilder) (span : Span) (v : Value)
    (size : Size) (values : alloc.vec.Vec Value)
    (kind : row.result = .List out)
    (checked : out.logical_size.check_value v = .ok (.Ok (), size))
    (inserted : alloc.vec.Vec.push out.values v = .ok values) :
    row.record span v = .ok (.Ok false, {row with result := .List ⟨values, size⟩}) := by
  simp only [Iteration.record, kind, ListBuilder.push, checked, inserted,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Std.uncurry_apply_pair]

theorem record_limit (row : Iteration) (out : ListBuilder) (span : Span) (v : Value)
    (size : Size) (limit : LinearIntervalExtract.value.SizeLimit) (failure : Failure)
    (kind : row.result = .List out)
    (checked : out.logical_size.check_value v = .ok (.Err limit, size))
    (diagnostic : LinearIntervalExtract.eval.collection_size_limit limit span (toStr "for") = .ok failure) :
    row.record span v = .ok (.Err failure, {row with result := .List ⟨out.values, size⟩}) := by
  simp only [Iteration.record, kind, ListBuilder.push, checked, core.result.Result.map_err,
    ListBuilder.push.closure.Insts.CoreOpsFunctionFnOnceTupleSizeLimitEvaluationFailure.call_once,
    diagnostic, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Std.uncurry_apply_pair,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
    bind_tc_ok]

theorem finish (row : Iteration) (out : ListBuilder) (list : OperandCall.value.Collection Value)
    (kind : row.result = .List out)
    (built : LinearIntervalExtract.value.Collection.with_layout out.values out.logical_size.layout = .ok list) :
    row.finish = .ok (.List list) := by
  simp only [Iteration.finish, kind, ListBuilder.finish, Size.collection_layout, built, Std.bind_ok]

end
end Feelite.IntervalList
