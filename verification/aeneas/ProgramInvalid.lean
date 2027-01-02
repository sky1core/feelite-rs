import ProgramSource

namespace Feelite.ProgramProof

open Aeneas Aeneas.Std
open ProgramExtract
open program (Program)
open evaluation_context (EvaluationContext)
open environment (EvaluationLimits)
open PowerBudgetExtract (Polls)
open feelite.diagnostic (Diagnostic)

noncomputable section

abbrev noWarnings := alloc.vec.Vec.new Diagnostic

abbrev stampFn :=
  Program.run.closure_1.Insts.CoreOpsFunctionFnMutTupleDiagnosticDiagnostic

abbrev mapping :=
  core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
    (core.iter.traits.iterator.IteratorVecIntoIter Diagnostic) stampFn

def EmptyMap (p : Program) : Prop :=
  ∃ it rest, core.iter.traits.iterator.Iterator.map.default
    (core.iter.traits.iterator.IteratorVecIntoIter Diagnostic) stampFn noWarnings p = .ok it ∧
      mapping.next it = .ok (none, rest)

theorem collect_empty {p : Program} (h : EmptyMap p) :
    ∃ it, core.iter.traits.iterator.Iterator.map.default
      (core.iter.traits.iterator.IteratorVecIntoIter Diagnostic) stampFn noWarnings p = .ok it ∧
      core.iter.traits.iterator.Iterator.collect.default mapping
        (core.iter.traits.collect.FromIteratorVec Diagnostic) it = .ok noWarnings := by
  obtain ⟨it, tail, make, stop⟩ := h
  refine ⟨it, make, ?_⟩
  simp only [core.iter.traits.iterator.Iterator.collect.default,
    alloc.vec.FromIteratorVec.from_iter,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter,
    Std.bind_ok]
  rw [alloc.vec.FromIteratorVec.iterToList]
  change core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
    (core.iter.traits.iterator.IteratorVecIntoIter Diagnostic) stampFn it =
    .ok (none, tail) at stop
  simp only [stop, Std.bind_ok, Std.uncurry_apply_pair]
  rfl

theorem returned_invalid :
  ProgramTake → ∀ (polls : Polls) (p : Program)
    (i : Inputs p) (ctx : EvaluationContext) (limits : EvaluationLimits),
    limitsOf p.environment = .ok limits → EmptyMap p → ∀ d : Diagnostic,
    OutcomeCall.eval.evaluate_host_aware_from_state.observed polls (start i ctx limits) p.program limits.steps =
      .ok (.Ok (.Invalid noWarnings d)) →
    Program.evaluate_with_context.observed polls p none ctx =
      .ok (.Ok (.Invalid noWarnings (mark i.source.source_id d))) := by
  intro take polls p i ctx limits configured empty d bad
  have opt := i.borrowed
  unfold Viewed at opt
  obtain ⟨_, run⟩ := host_result take polls p i ctx limits configured _ bad
  obtain ⟨it, create, collected⟩ := collect_empty empty
  have stamp := stamped p i d
  unfold applySource at stamp
  unfold mapping stampFn at collected
  unfold stampFn at create
  simp only [Program.evaluate_with_context.observed, Program.run.observed, core.option.Option.map, opt,
    initial_evaluator, run, Std.bind_ok, Std.uncurry_apply_pair, stamp, alloc.vec.IntoIteratorVec.into_iter]
  erw [Std.bind_ok, create, Std.bind_ok, collected, Std.bind_ok, Std.bind_ok]
  rfl

theorem invalid_value (p : Program) (d : Diagnostic)
    (bad : Program.evaluate p = .ok (.Ok (.Invalid noWarnings d))) :
    Program.evaluate_value p = .ok (.Err (.Diagnostic d)) := by
  simp only [Program.evaluate_value, bad, core.result.Result.map_err, Std.bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, ProgramExtract.outcome.EvaluationOutcome.into_value_result,
    OutcomeCall.outcome.EvaluationOutcome.into_value_result,
    ProgramExtract.Tuple.Insts.CoreOpsFunctionFnOnceTupleDiagnosticValueEvaluationError.call_once,
    ProgramExtract.outcome.ValueEvaluationError.Diagnostic.constructor, bind_tc_ok]

end
end Feelite.ProgramProof
