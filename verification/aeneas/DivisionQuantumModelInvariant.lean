import DivisionQuantumModelArithmetic

namespace Feelite.QuantumModelInvariant
open Aeneas Aeneas.Std Result
open Feelite.DivisionSpec Feelite.DivisionCorePremises Feelite.QuantumControl Feelite.QuantumModelArithmetic

structure InvAt (n d steps i : Nat) (delta : Int) (s : LoopState) : Prop where
  index : i ≤ steps
  place : s.2.2.val = delta - (i : Int)
  coefficient : coefficientValue s.1 = quotientPrefix n d i
  remainder : coefficientValue s.2.1 = quotientRemainder n d i
  past : ∀ j < i, quotientRemainder n d j ≠ 0

end Feelite.QuantumModelInvariant
