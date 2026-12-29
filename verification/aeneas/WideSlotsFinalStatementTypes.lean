import ProgramEvaluation
import RestatementView

namespace Feelite.WideSlotsFinalStatementTypes

open Aeneas.Std ProgramExtract

def defaultSlots : Prop :=
  ∃ slots, number.WideSlots.Insts.CoreDefaultDefault.default = .ok slots ∧
    RestatementView.ValidSlots slots

def evaluatorDefault : Prop :=
  ∃ state, program.Evaluator.Insts.CoreDefaultDefault.default = .ok state ∧
    RestatementView.ValidSlots state.wide_slots

def evaluatorNew : Prop :=
  ∃ state, program.Evaluator.new = .ok state ∧ RestatementView.ValidSlots state.wide_slots

end Feelite.WideSlotsFinalStatementTypes
