import ProgramEvaluation
import RestatementView

namespace Feelite.CProgramEntry

open Aeneas Aeneas.Std
open RestatementView (CloneReturns)

def ConstantReturns (constants : List OperandCall.value.Value) (index : Nat) : Prop :=
  ∀ ptr, constants[index]? = some (.Number (.Wide ptr)) → CloneReturns ptr

end Feelite.CProgramEntry
