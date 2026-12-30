import DivisionLimbQuotient

namespace Feelite.QuantumControl

open Aeneas Aeneas.Std Result ControlFlow
open DivisionCorePremises (QuantumFn QuantumResult)
open feelite_decnum (Uint256)
open feelite_decnum
open feelite_decnum.fixed_division


noncomputable section

abbrev LoopState := Uint256 × Uint256 × I128

def negativeShift (quotient remainder : Uint256) (shift quantum : I128) :
    Result QuantumResult := do
  let magnitude ← -. shift
  let places ← lift (IScalar.hcast .U128 magnitude)
  let (coefficient, dropped) ←
    Uint256.Insts.Feelite_decnumDecimal_discardDiscardCoefficient.discard quotient places
  let remainderZero ← Uint256.is_zero remainder
  let midpoint ← decimal_discard.Discard.midpoint dropped (!remainderZero)
  let nonzero ← decimal_discard.Discard.nonzero dropped
  if nonzero then
    ok (.Ok ⟨coefficient, quantum, midpoint, true⟩)
  else
    ok (.Ok ⟨coefficient, quantum, midpoint, !remainderZero⟩)

end
end Feelite.QuantumControl
