import PowerAccountSpend
import RoundedPowerDriverProof

namespace Feelite.PowerAccountCaller

open Aeneas Aeneas.Std
open PowerBudgetExtract
open PowerBudgetExtract.eval.state (Evaluation)
open RoundedPowerDriver (Ended spend pass settle)
open BoundaryPowerSpec (PowerOperands PowerPrecision)
open Aeneas.Std.ControlFlow
open Feelite.PowerAccountSpend

open RestatementView (ValidSlots)

abbrev Step := ControlFlow RoundedPowerDriver.LoopState ((Ended × Usize) × feelite.number.WideSlots)

def ValidStep : Step → Prop
  | .cont next => ValidSlots next.2.2.2
  | .done out => ValidSlots out.2

noncomputable def beforeStage (isStop : outcome.RuntimeFailure → Bool)
    (state : Evaluation) (span : diagnostic.Span) (operation : Str) (units : Usize)
    (runStage : Usize → Result Step) : Result Step := do
  let (decision, left) ← accountObserved isStop state span operation units
  match decision with
  | .inr ended => Result.ok (done ((ended, left), state.wide_slots))
  | .inl u => runStage u

theorem before_stage_matches_spend (isStop : outcome.RuntimeFailure → Bool)
    (stop : Bool) (state : Evaluation) (span : diagnostic.Span) (operation : Str) (units : Usize)
    (runStage : Usize → Result Step)
    (debit : units ≠ 0#usize → Debit isStop stop state span operation units) :
  beforeStage isStop state span operation units runStage =
      match spend stop state.operations units with
      | .inr ended => .ok (done ((ended, state.operations), state.wide_slots))
      | .inl left => runStage left := by
  unfold beforeStage
  rw [matches_spend isStop stop state span operation units debit]
  cases spend stop state.operations units <;> simp

def budgetSpan (s : BoundaryPowerSpec.Span) : diagnostic.Span :=
  ⟨s.start, s.end, s.line, s.column⟩

theorem pass_with_account {isStop : outcome.RuntimeFailure → Bool}
    {stops : ℕ → Bool} (state : Evaluation) (span : BoundaryPowerSpec.Span)
    (operands : PowerOperands) (index : ℕ) (precision : PowerPrecision)
    {operations blocks units : Usize} {width : U128}
    (bound : feelite.eval.numeric.PowerOperands.stage_bound operands precision =
      .ok (operations, width))
    (wide : feelite.eval.wide_work_units width = .ok blocks)
    (product : feelite.core.num.Usize.saturating_mul operations blocks = .ok units)
    (mapping : Failures isStop) (opt : OptionResult)
    (test : units ≠ 0#usize → Checked state (stops index))
    (diagnostic : units ≠ 0#usize → stops index = false →
      Usize.checked_sub state.operations units = none → LimitError (budgetSpan span) (toStr "**")) (slotsValid : ValidSlots state.wide_slots) :
  let run := pass stops span operands (index, state.operations, precision, state.wide_slots)
  run =
      beforeStage isStop state (budgetSpan span) (toStr "**") units
        (fun left => settle span operands index precision left state.wide_slots) ∧ ∀ out, run = .ok out → ValidStep out := by
  dsimp only
  constructor
  · rw [before_stage_matches_spend isStop (stops index) _ _ _ _ _
      (fun nz => debit mapping opt (test nz) (diagnostic nz))]
    change (do
      let pair ← feelite.eval.numeric.PowerOperands.stage_bound operands precision
      let blocks ← feelite.eval.wide_work_units pair.2
      let units ← feelite.core.num.Usize.saturating_mul pair.1 blocks
      match spend (stops index) state.operations units with
      | .inr ended => .ok (done ((ended, state.operations), state.wide_slots))
      | .inl left => settle span operands index precision left state.wide_slots) = _
    simp [bound, wide, product]
  · intro out run
    cases out <;> exact RoundedPowerDriver.pass_preserves_slots slotsValid run

end Feelite.PowerAccountCaller

#print axioms Feelite.PowerAccountCaller.before_stage_matches_spend
#print axioms Feelite.PowerAccountCaller.pass_with_account
