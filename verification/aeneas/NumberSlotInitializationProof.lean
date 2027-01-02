import EvaluationSlotsFinalStatementTypes

namespace Feelite.NumberSlotInitializationProof

open Aeneas Aeneas.Std ProgramExtract RestatementView

theorem default_slots : WideSlotsFinalStatementTypes.defaultSlots := by
  refine ⟨_, rfl, ?_⟩
  change 0 < 8
  decide

theorem evaluator_default : WideSlotsFinalStatementTypes.evaluatorDefault := by
  obtain ⟨slots, init, valid⟩ := default_slots
  unfold WideSlotsFinalStatementTypes.evaluatorDefault
  simp only [program.Evaluator.Insts.CoreDefaultDefault.default,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default, LinearExtract.alloc.vec.Vec.Insts.CoreDefaultDefault.default,
    init, Std.bind_ok]
  exact ⟨_, rfl, valid⟩

theorem evaluator_new : WideSlotsFinalStatementTypes.evaluatorNew := evaluator_default

theorem with_context : EvaluationSlotsFinalStatementTypes.withContext := by
  intro input scale context slots limits valid
  simp only [eval.state.Evaluation.with_context, PowerBudgetExtract.eval.state.Evaluation.with_context,
    Std.lift, Std.bind_ok, PowerBudgetExtract.environment.DivisionMode.Insts.CoreDefaultDefault.default,
    ProgramExtract.environment.DivisionMode.Insts.CoreDefaultDefault.default]
  exact ⟨_, rfl, valid⟩

theorem with_default_slots : EvaluationSlotsFinalStatementTypes.withDefaultSlots := by
  intro input scale context limits
  obtain ⟨slots, init, valid⟩ := default_slots
  obtain ⟨state, run, validState⟩ := with_context input scale context slots limits valid
  exact ⟨slots, state, init, valid, run, validState⟩

#print axioms default_slots
#print axioms evaluator_default
#print axioms evaluator_new
#print axioms with_context
#print axioms with_default_slots

end Feelite.NumberSlotInitializationProof
