import WideSlotsFinalStatementTypes

namespace Feelite.EvaluationSlotsFinalStatementTypes

open ProgramExtract RestatementView

def withContext : Prop :=
  ∀ input scale context slots, ValidSlots slots →
    ∃ state, eval.state.Evaluation.with_context input scale context slots = .ok state ∧
      ValidSlots state.wide_slots

def withDefaultSlots : Prop :=
  ∀ input scale context, ∃ slots state,
    number.WideSlots.Insts.CoreDefaultDefault.default = .ok slots ∧ ValidSlots slots ∧
    eval.state.Evaluation.with_context input scale context slots = .ok state ∧
    ValidSlots state.wide_slots

end Feelite.EvaluationSlotsFinalStatementTypes
